# SPDX-License-Identifier: GPL-3.0-or-later
# Schedulers: the three things a batch asks of a scheduler: submit a job array, say which tasks are still active, cancel the array. `SlurmScheduler` runs `sbatch`, `squeue` and
# `scancel`; `MockScheduler` runs the very same batch script as local processes with the environment Slurm would give them (SLURM_ARRAY_TASK_ID, SLURM_CPUS_PER_TASK, SLURM_MEM_PER_NODE,
# SLURM_JOB_END_TIME), and can deliver the warning signal, so the fast suite exercises the script, its trap and the share runner without a cluster. PBS and LSF are other subtypes.
# Method: thin wrappers over the scheduler's command-line tools; ref: sbatch(1) (--parsable, --array, --signal), squeue(1) (-h -r -o %T), scancel(1).

abstract type Scheduler end

"""
    submit_array(scheduler, script, ntasks; workdir) -> String

Submit the batch script `script` (a path) as an array of `ntasks` tasks (indices 0 .. ntasks - 1); returns the job id.
"""
function submit_array end

"""
    active_states(scheduler, id) -> Vector{String}

The states of the tasks of array `id` that have not finished (pending, running, ...); empty when every task has ended.
"""
function active_states end

"Cancel every task of array `id`."
function cancel_array end

"The scheduler of a real Slurm cluster: `sbatch --parsable`, `squeue`, `scancel` (they must be on the PATH of the controller)."
struct SlurmScheduler <: Scheduler
    sbatch::String
    squeue::String
    scancel::String
end
SlurmScheduler(; sbatch = "sbatch", squeue = "squeue", scancel = "scancel") = SlurmScheduler(sbatch, squeue, scancel)

function submit_array(s::SlurmScheduler, script::AbstractString, ntasks::Integer; workdir::AbstractString = pwd())
    out = readchomp(setenv(`$(s.sbatch) --parsable $script`; dir = workdir))
    id = first(split(out, ';'))                                          # "jobid" or "jobid;cluster"
    isempty(id) && error("sbatch printed no job id: $(repr(out))")
    return String(id)
end
function active_states(s::SlurmScheduler, id::AbstractString)
    out = try readchomp(`$(s.squeue) -h -r -j $id -o %T`) catch; "" end         # a finished job is unknown to squeue
    return String[strip(l) for l in split(out, '\n') if !isempty(strip(l))]
end
cancel_array(s::SlurmScheduler, id::AbstractString) = (try run(`$(s.scancel) $id`) catch end; nothing)

"""
    MockScheduler()

Runs each task of an array as a local `bash <script>` process with the Slurm variables set from the `#SBATCH` lines of the script (`--cpus-per-task`, `--mem`, `--time`, `--array`). Used by the tests;
`signal!(mock, id, task)` delivers the warning signal (USR1) to the script of a task, as `--signal=B:USR1@...` does before the time limit.
"""
mutable struct MockScheduler <: Scheduler
    procs::Dict{String,Vector{Base.Process}}
    next::Int
    env::Dict{String,String}
end
MockScheduler(; env = Dict{String,String}()) = MockScheduler(Dict{String,Vector{Base.Process}}(), 1000, Dict{String,String}(env))

# "HH:MM:SS", "D-HH:MM:SS", "MM:SS" or minutes, in seconds
function slurm_time_seconds(t::AbstractString)
    days = 0
    s = String(strip(t))
    if occursin('-', s)
        d, s = split(s, '-'; limit = 2)
        days = parse(Int, d)
        parts = parse.(Int, split(s, ':'))
        h = length(parts) >= 1 ? parts[1] : 0; m = length(parts) >= 2 ? parts[2] : 0; sec = length(parts) >= 3 ? parts[3] : 0
        return days * 86400 + h * 3600 + m * 60 + sec
    end
    parts = parse.(Int, split(s, ':'))
    length(parts) == 1 && return parts[1] * 60
    length(parts) == 2 && return parts[1] * 60 + parts[2]
    return parts[1] * 3600 + parts[2] * 60 + parts[3]
end

function submit_array(m::MockScheduler, script::AbstractString, ntasks::Integer; workdir::AbstractString = pwd())
    text = read(script, String)
    opt(name) = (mm = match(Regex("^#SBATCH --$name=(\\S+)\$", "m"), text); mm === nothing ? nothing : String(mm.captures[1]))
    id = string(m.next); m.next += 1
    cpus = something(opt("cpus-per-task"), "1")
    mem = opt("mem"); mem_mib = mem === nothing ? nothing : string(parse(Int, replace(mem, r"[MmGg]$" => "")) * (endswith(lowercase(mem), "g") ? 1024 : 1))
    limit = opt("time") === nothing ? 3600 : slurm_time_seconds(opt("time"))
    procs = Base.Process[]
    for t in 0:ntasks - 1
        env = Dict{String,String}("SLURM_JOB_ID" => string(id, "_", t), "SLURM_ARRAY_JOB_ID" => id, "SLURM_ARRAY_TASK_ID" => string(t), "SLURM_CPUS_PER_TASK" => cpus,
                                  "SLURM_JOB_END_TIME" => string(round(Int, time()) + limit))
        mem_mib === nothing || (env["SLURM_MEM_PER_NODE"] = mem_mib)
        merge!(env, m.env)
        log = open(string(script, ".", t, ".out"), "w")
        push!(procs, run(pipeline(setenv(`bash $script`, merge(Dict{String,String}(ENV), env); dir = workdir); stdout = log, stderr = log); wait = false))
    end
    m.procs[id] = procs
    return id
end
active_states(m::MockScheduler, id::AbstractString) = String["RUNNING" for p in get(m.procs, id, Base.Process[]) if Base.process_running(p)]
function cancel_array(m::MockScheduler, id::AbstractString)
    for p in get(m.procs, id, Base.Process[])
        Base.process_running(p) && try kill(p, Base.SIGKILL) catch end
    end
    return nothing
end

"Deliver the warning signal (USR1) to the batch script of task `task` of array `id` (a mock array)."
function signal!(m::MockScheduler, id::AbstractString, task::Integer = 0)
    p = m.procs[id][task + 1]
    Base.process_running(p) && run(`kill -USR1 $(getpid(p))`)
    return nothing
end
