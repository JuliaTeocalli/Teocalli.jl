# SPDX-License-Identifier: GPL-3.0-or-later
# The `slurm` backend: one job array per memory class. Task i of the array runs `run_share` over its share of the class's jobs (jobs j with j mod ntasks == i): a light controller process
# in the allocation that starts one warm worker with the whole allocation's threads and runs the share on it, so a job that runs out of memory takes down only the worker. Each job's budget
# is `ExecutionConfig(:cluster)` of the allocation with the class's time and shedding settings. The warning signal of `--signal=B:USR1@<margin>` is trapped by the batch script, which touches
# the cancel file of the task: the running job stops as `interrupted` with its finished degrees kept, and the share stops. The scheduler's end is never reached by a job: the signal comes `signal_margin`
# seconds before it, and the jobs' own deadline is `deadline_margin` (120 s) before it.
# Method: job arrays with a signal trap in the batch script; ref: sbatch(1) (--array, --signal=B:), Slurm documentation "Job Array Support".

"""
    SlurmBackend(; scheduler = SlurmScheduler(), partition, account, classes, ...)
    SlurmBackend(config_path; kw...)

Slurm job arrays, one per memory class. `partition`, `account` and `extra_sbatch` (lines like `"--constraint=skylake"`) go into the batch script; a task takes about `jobs_per_task` jobs (at most `max_tasks`
tasks per array); `signal_margin` is the number of seconds before the time limit at which Slurm sends USR1; `poll_seconds` the interval at which the controller asks the scheduler. `julia` is the Julia
executable on the compute nodes (default: this one, with its flags), `project` the project of the workers, `env` environment variables for the tasks, `preload` a file each process includes first.

The config file is JSON: `{"partition", "account", "max_tasks", "jobs_per_task", "signal_margin", "poll_seconds", "julia", "project", "env", "extra_sbatch",
"classes": [{"name", "cpus", "mem_gib", "time", "seconds"}...]}`, the classes from smallest to largest. `mem_gib` is the allocation (`--mem`); a job's budget is 0.85 of it.
"""
Base.@kwdef struct SlurmBackend <: Backend
    scheduler::Scheduler = SlurmScheduler()
    partition::Union{Nothing,String} = nothing
    account::Union{Nothing,String} = nothing
    extra_sbatch::Vector{String} = String[]
    max_tasks::Int = 100
    jobs_per_task::Int = 20
    signal_margin::Int = 300
    poll_seconds::Float64 = 30.0
    julia::Union{Nothing,String} = nothing
    julia_flags::Vector{String} = String[]
    project::Union{Nothing,String} = nothing
    env::Dict{String,String} = Dict{String,String}()
    preload::Union{Nothing,String} = nothing
    max_jobs::Int = 50
    restart_rss::Float64 = 0.5
    local_copy_threshold::Int = LOCAL_COPY_THRESHOLD
    classes::Union{Nothing,Vector{MemoryClass}} = nothing
end

"The classes of a Slurm config: each allocation `mem_gib` gives a job the budget 0.85 x that, `cpus` threads, and `seconds` per job (default none)."
function slurm_class(c::AbstractDict)
    cpus = Int(get(c, "cpus", 1)); mem = round(Int, Float64(c["mem_gib"]) * GiB)
    secs = get(c, "seconds", nothing)
    exec = ExecutionConfig(:cluster; env = Dict{String,String}(), cgroup = nothing, memory = round(Int, 0.85 * mem), workers = cpus, seconds = secs === nothing ? Inf : Float64(secs),
                           gc_hint = round(Int, 0.85 * mem))
    return MemoryClass(String(c["name"]), exec; time = String(get(c, "time", "04:00:00")))
end

function SlurmBackend(config::AbstractString; kw...)
    d = parse_json(read(config, String))
    names = Set(["partition", "account", "max_tasks", "jobs_per_task", "signal_margin", "poll_seconds", "julia", "project", "env", "extra_sbatch", "classes", "preload", "max_jobs", "restart_rss"])
    bad = [k for k in keys(d) if !(k in names)]
    isempty(bad) || throw(ArgumentError("SlurmBackend: unknown key $(join(sort!(bad), ", ")) in $config; the keys are $(join(sort!(collect(names)), ", "))"))
    haskey(d, "classes") && !isempty(d["classes"]) || throw(ArgumentError("SlurmBackend: $config has no classes"))
    opts = Dict{Symbol,Any}()
    for k in ("partition", "account", "julia", "project", "preload"); haskey(d, k) && (opts[Symbol(k)] = String(d[k])); end
    for k in ("max_tasks", "jobs_per_task", "signal_margin", "max_jobs"); haskey(d, k) && (opts[Symbol(k)] = Int(d[k])); end
    for k in ("poll_seconds", "restart_rss"); haskey(d, k) && (opts[Symbol(k)] = Float64(d[k])); end
    haskey(d, "env") && (opts[:env] = Dict{String,String}(String(k) => String(v) for (k, v) in d["env"]))
    haskey(d, "extra_sbatch") && (opts[:extra_sbatch] = String[String(x) for x in d["extra_sbatch"]])
    return SlurmBackend(; opts..., classes = MemoryClass[slurm_class(c) for c in d["classes"]], kw...)
end

"The classes a backend brings with it (`nothing`: the caller gives them)."
backend_classes(::Backend) = nothing
backend_classes(b::SlurmBackend) = b.classes

shq(x) = Base.shell_escape(x)

"The command of a process of the batch (the controller of a share): this Julia, the project, one thread."
function batch_julia_cmd(b::SlurmBackend; threads::Integer = 1)
    julia = b.julia === nothing ? Base.julia_cmd() : `$(b.julia)`
    project = b.project === nothing ? something(Base.active_project(), "@.") : b.project
    return `$julia --project=$project --startup-file=no -t $threads $(b.julia_flags)`
end

"""
    slurm_script(b, cls, manifest, ntasks, root, tag) -> String

The batch script of one array: the `#SBATCH` lines (`--array`, `--cpus-per-task`, `--mem`, `--time`, `--signal=B:USR1@margin`, partition, account), the cancel file of the task, the trap that touches it on
USR1, and the share runner started in the background and waited for again after a trapped signal (`wait` returns early when a trap runs).
"""
function slurm_script(b::SlurmBackend, cls::MemoryClass, manifest::AbstractString, ntasks::Integer, root::AbstractString, tag::AbstractString)
    io = IOBuffer()
    println(io, "#!/bin/bash")
    println(io, "#SBATCH --job-name=teocalli-", cls.name)
    println(io, "#SBATCH --array=0-", ntasks - 1)
    println(io, "#SBATCH --cpus-per-task=", cls.exec.workers)
    println(io, "#SBATCH --mem=", slurm_mem_mib(cls), "M")
    println(io, "#SBATCH --time=", cls.time)
    println(io, "#SBATCH --signal=B:USR1@", b.signal_margin)
    println(io, "#SBATCH --output=", joinpath(logs_dir(root), string("slurm-", tag, "-%a.out")))
    b.partition === nothing || println(io, "#SBATCH --partition=", b.partition)
    b.account === nothing || println(io, "#SBATCH --account=", b.account)
    for x in b.extra_sbatch; println(io, "#SBATCH ", x); end
    println(io, "mkdir -p ", shq(logs_dir(root)), " ", shq(control_dir(root)))
    println(io, "export TEOCALLI_CANCEL_FILE=", shq(joinpath(control_dir(root), "cancel.")), "\"\${SLURM_ARRAY_JOB_ID:-0}_\${SLURM_ARRAY_TASK_ID:-0}\"")
    println(io, "rm -f \"\$TEOCALLI_CANCEL_FILE\"")
    for (k, v) in sort!(collect(b.env); by = first)
        # a value with a `$` is expanded by the shell on the node (for example "$TMPDIR/teocalli-depot-$SLURM_JOB_ID"); any other is quoted literally
        println(io, "export ", k, "=", occursin('$', v) ? string('"', replace(v, r"([\"`])" => s"\"), '"') : shq(v))
    end
    println(io, "trap 'touch \"\$TEOCALLI_CANCEL_FILE\"' USR1")
    cmd = `$(batch_julia_cmd(b)) -e "using Teocalli; Teocalli.Batch.run_share(ARGS[1])" $manifest`
    println(io, shq(cmd), " &")
    println(io, "pid=\$!")
    println(io, "wait \$pid; rc=\$?")
    println(io, "while kill -0 \$pid 2>/dev/null; do wait \$pid; rc=\$?; done")
    println(io, "exit \$rc")
    return String(take!(io))
end

const SUBMISSIONS = Threads.Atomic{Int}(0)

function run_group(b::SlurmBackend, br::BatchRun, cls::MemoryClass, entries::Vector{GroupEntry})
    isempty(entries) && return nothing
    root = br.root
    n = Threads.atomic_add!(SUBMISSIONS, 1)
    tag = string(Dates.format(Dates.now(), "yyyymmddTHHMMSS"), "-", getpid(), "-", n, "-", cls.name)
    ntasks = clamp(cld(length(entries), max(b.jobs_per_task, 1)), 1, b.max_tasks)
    mkpath(joinpath(root, "manifests")); mkpath(logs_dir(root)); mkpath(control_dir(root))
    manifest = joinpath(root, "manifests", tag * ".json")
    ex = cls.exec
    write_atomic(manifest, canonical_json(Dict{String,Any}(
        "root" => root, "class" => cls.name, "time" => cls.time, "ntasks" => ntasks, "tag" => tag,
        "overrides" => Dict{String,Any}("seconds" => isfinite(ex.seconds) ? ex.seconds : nothing, "memory_fraction" => ex.memory_fraction, "memo_shedding" => String(ex.memo_shedding),
                                        "store" => ex.store, "store_limit" => ex.store_limit, "store_mode" => String(ex.store_mode),
                                        "saved_em_data" => ex.saved_em_data, "store_verify" => String(ex.store_verify),
                                        "coset_limit" => ex.coset_limit, "cover_limit" => ex.cover_limit),
        "options" => Dict{String,Any}("julia" => b.julia, "julia_flags" => b.julia_flags, "project" => b.project, "env" => b.env, "preload" => b.preload, "max_jobs" => b.max_jobs, "restart_rss" => b.restart_rss, "local_copy_threshold" => b.local_copy_threshold),
        "jobs" => Any[Dict{String,Any}("id" => e.id, "attempt" => e.attempt, "job" => job_dict(e.job)) for e in entries])))
    script = joinpath(root, "manifests", tag * ".sbatch")
    write_atomic(script, slurm_script(b, cls, manifest, ntasks, root, tag))
    id = submit_array(b.scheduler, script, ntasks; workdir = root)
    say(br, "submitted array ", id, " (", ntasks, " task", ntasks == 1 ? "" : "s", ", ", length(entries), " jobs, class ", cls.name, ")")
    write_atomic(joinpath(root, "manifests", tag * ".jobid"), id)
    try
        while !isempty(active_states(b.scheduler, id))
            sleep(b.poll_seconds)
        end
    catch e
        e isa InterruptException || rethrow()
        cancel_array(b.scheduler, id)
        br.stop[] = true
    end
    if any(f -> startswith(f, "stopped." * tag), readdir(control_dir(root)))        # a task left early on the warning signal: the batch ends here
        br.stop[] = true
    end
    return nothing
end

"""
    run_share(manifest; task = SLURM_ARRAY_TASK_ID) -> Nothing

What task `task` of a Slurm array runs: its share of the jobs of the manifest, one after another on one warm worker started with the allocation's threads and memory
(`ExecutionConfig(:cluster)`). Stops, leaving the rest of the share to a rerun, when the cancel file of the task (`TEOCALLI_CANCEL_FILE`) appears, and then writes `control/stopped.<tag>.<task>`.
"""
function run_share(manifest::AbstractString; task::Integer = parse(Int, get(ENV, "SLURM_ARRAY_TASK_ID", "0")), env::AbstractDict = ENV)
    m = parse_json(read(manifest, String))
    root = String(m["root"]); tag = String(m["tag"]); ntasks = Int(m["ntasks"])
    opt = m["options"]
    preload = opt["preload"]
    preload === nothing || Base.include(Main, String(preload))
    a = Teocalli.slurm_allocation(env)
    ov = m["overrides"]
    exec = ExecutionConfig(:cluster; env, workers = something(a.cpus, 1), seconds = ov["seconds"] === nothing ? Inf : Float64(ov["seconds"]), memory_fraction = Float64(ov["memory_fraction"]),
                           memo_shedding = Symbol(ov["memo_shedding"]), store = ov["store"], store_limit = Int(ov["store_limit"]), store_mode = Symbol(ov["store_mode"]),
                           saved_em_data = Bool(get(ov, "saved_em_data", false)), store_verify = Symbol(get(ov, "store_verify", "sampled")),
                           coset_limit = Int(get(ov, "coset_limit", Teocalli.DEFAULT_COSET_LIMIT)), cover_limit = Int(get(ov, "cover_limit", Teocalli.DEFAULT_COVER_LIMIT)))
    cls = MemoryClass(String(m["class"]), exec; time = String(m["time"]))
    backend = LocalBackend(; workers = 1, max_jobs = Int(opt["max_jobs"]), restart_rss = Float64(opt["restart_rss"]), julia_flags = String[opt["julia_flags"]...],
                           project = opt["project"] === nothing ? nothing : String(opt["project"]), env = Dict{String,String}(String(k) => String(v) for (k, v) in opt["env"]),
                           preload = preload === nothing ? nothing : String(preload), local_copy_threshold = Int(get(opt, "local_copy_threshold", LOCAL_COPY_THRESHOLD)))
    cancel_file = get(env, "TEOCALLI_CANCEL_FILE", joinpath(control_dir(root), string("cancel.share-", tag, "-", task)))
    br = BatchRun(root; verbose = true)
    jobs = m["jobs"]
    queue = Channel{GroupEntry}(length(jobs))
    for (i, j) in enumerate(jobs)
        (i - 1) % ntasks == task || continue
        put!(queue, GroupEntry(job_from_dict(j["job"]), String(j["id"]), Int(j["attempt"])))
    end
    close(queue)
    watcher = @async while !br.stop[]
        isfile(cancel_file) && (br.stop[] = true)
        sleep(0.2)
    end
    run_entries!(br, queue, cls, exec, () -> start_worker(backend, br, cls, 1; cancel_file), backend)
    if br.stop[] || isfile(cancel_file)
        mkpath(control_dir(root))
        write(joinpath(control_dir(root), string("stopped.", tag, ".", task)), "the share stopped on the warning signal or a cancellation\n")
    end
    br.stop[] = true
    return nothing
end
