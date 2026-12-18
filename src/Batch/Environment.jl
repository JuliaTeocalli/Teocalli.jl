# SPDX-License-Identifier: GPL-3.0-or-later
# The Julia environment of a batch.A setup job instantiates and precompiles the project into a shared depot (`setup_depot`, `setup_script`/`run_setup!` on Slurm); compute jobs run offline
# (`JULIA_PKG_OFFLINE=true`) with that depot read-only behind a private writable one (`worker_env`: `JULIA_DEPOT_PATH=private:shared`), so no compute job touches the network or the shared file system for
# writing. `measure_startup` times a worker's start and first-job compilation, and `sysimage_advice` says whether a sysimage (contrib/sysimage.jl, PackageCompiler) is worth it.
# Method: a shared precompiled depot behind a private one, offline package operations; ref: Julia manual, "Environment variables" (JULIA_DEPOT_PATH, JULIA_PKG_OFFLINE), Pkg documentation.

"""
    worker_env(; shared_depot = nothing, private_depot = nothing, offline = true) -> Dict{String,String}

The environment variables of a compute process: `JULIA_DEPOT_PATH` is `private_depot` (writable: caches that the shared one lacks go there), then `shared_depot` (read-only), then, through a trailing separator, the depots Julia ships with (without
them every worker would precompile the standard libraries again: measured 60 s against 1.5 s to load Teocalli), and
`JULIA_PKG_OFFLINE=true` unless `offline = false`. Pass it as `env` of a backend. On Slurm a value may contain shell variables (`"\$TMPDIR/teocalli-depot-\$SLURM_JOB_ID"`), which the batch script expands
on the node.
"""
function worker_env(; shared_depot::Union{Nothing,AbstractString} = nothing, private_depot::Union{Nothing,AbstractString} = nothing, offline::Bool = true)
    env = Dict{String,String}()
    depots = String[d for d in (private_depot, shared_depot) if d !== nothing]
    sep = Sys.iswindows() ? ";" : ":"
    isempty(depots) || (env["JULIA_DEPOT_PATH"] = join(depots, sep) * sep)          # the trailing separator keeps Julia's own depots (the standard-library caches are there): without it every worker precompiles them again
    offline && (env["JULIA_PKG_OFFLINE"] = "true")
    return env
end

"""
    setup_depot(depot; project = Base.active_project(), julia = Base.julia_cmd()) -> Nothing

Instantiate and precompile `project` into the depot `depot` (a fresh Julia with `JULIA_DEPOT_PATH = depot`): the one step of a cluster setup that needs the network, run once on a login node or as
the setup job. Throws if it fails.
"""
function setup_depot(depot::AbstractString; project::Union{Nothing,AbstractString} = Base.active_project(), julia::Cmd = Base.julia_cmd())
    mkpath(depot)
    proj = project === nothing ? "@." : String(project)
    cmd = `$julia --project=$proj --startup-file=no -e "using Pkg; Pkg.instantiate(); Pkg.precompile()"`
    run(setenv(cmd, merge(Dict{String,String}(ENV), Dict("JULIA_DEPOT_PATH" => String(depot)))))
    return nothing
end

"""
    setup_script(b::SlurmBackend, depot; cpus = 4, mem_gib = 16, time = "01:00:00") -> String

The batch script of the setup job: one task that runs `setup_depot` for `depot` with the backend's Julia and project. `run_setup!` submits it and waits.
"""
function setup_script(b::SlurmBackend, depot::AbstractString; cpus::Integer = 4, mem_gib::Real = 16, time::AbstractString = "01:00:00")
    io = IOBuffer()
    println(io, "#!/bin/bash")
    println(io, "#SBATCH --job-name=teocalli-setup")
    println(io, "#SBATCH --cpus-per-task=", cpus)
    println(io, "#SBATCH --mem=", round(Int, mem_gib * 1024), "M")
    println(io, "#SBATCH --time=", time)
    b.partition === nothing || println(io, "#SBATCH --partition=", b.partition)
    b.account === nothing || println(io, "#SBATCH --account=", b.account)
    for x in b.extra_sbatch; println(io, "#SBATCH ", x); end
    println(io, "mkdir -p ", shq(depot))
    println(io, "export JULIA_DEPOT_PATH=", shq(depot))
    project = b.project === nothing ? something(Base.active_project(), "@.") : b.project
    julia = b.julia === nothing ? Base.julia_cmd() : `$(b.julia)`
    println(io, shq(`$julia --project=$project --startup-file=no -e "using Pkg; Pkg.instantiate(); Pkg.precompile()"`))
    return String(take!(io))
end

"Submit the setup job (`setup_script`) through the backend's scheduler and wait for it to end. The compute jobs of the batch should then use `worker_env(shared_depot = depot, ...)`."
function run_setup!(b::SlurmBackend, depot::AbstractString; root::AbstractString, kw...)
    mkpath(joinpath(root, "manifests")); mkpath(logs_dir(root))
    script = joinpath(root, "manifests", "setup.sbatch")
    write_atomic(script, setup_script(b, depot; kw...))
    id = submit_array(b.scheduler, script, 1; workdir = root)
    while !isempty(active_states(b.scheduler, id))
        sleep(b.poll_seconds)
    end
    return id
end

"""
    measure_startup(; backend = LocalBackend(), exec = ExecutionConfig(memory = 4 GiB)) -> NamedTuple

Times, in a fresh worker process, the start (`startup`: until the worker has loaded Teocalli and says it is ready) and the compilation of the first job (`compile`: the time of the first small job minus the
time of the second, a different but equally small one). `(startup, compile, first_job, second_job)` in seconds.
"""
function measure_startup(; backend::LocalBackend = LocalBackend(), exec::ExecutionConfig = ExecutionConfig(; memory = 4 * GiB, workers = 1))
    root = mktempdir()
    br = BatchRun(root)
    cls = MemoryClass("measure", exec)
    t0 = time()
    w = start_worker(backend, br, cls, 1; cancel_file = joinpath(root, "control", "cancel.measure"))
    startup = time() - t0
    try
        times = Float64[]
        for j in (constructor_job(:sphere, 2; n = 3), constructor_job(:sphere, 3; n = 3))
            id = job_id(j); e = GroupEntry(j, id, 1)
            t1 = time()
            r = run_on_worker!(w, br, e, cls, effective_exec(backend, cls))
            r.kind === :done || error("measure_startup: the probe job did not run: $(r.message)")
            push!(times, time() - t1)
        end
        return (; startup, compile = max(times[1] - times[2], 0.0), first_job = times[1], second_job = times[2])
    finally
        stop_worker!(w)
        rm(root; recursive = true, force = true)
    end
end

"""
    sysimage_advice(; startup, compile, median_job) -> NamedTuple

`(advise, fraction)`: a sysimage is worth building when the start-up plus the first-job compilation exceed 5 % of the median job's time (`fraction > 0.05`).
"""
function sysimage_advice(; startup::Real, compile::Real, median_job::Real)
    fraction = median_job > 0 ? (startup + compile) / median_job : Inf
    return (; advise = fraction > 0.05, fraction)
end
