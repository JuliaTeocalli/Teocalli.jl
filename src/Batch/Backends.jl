# SPDX-License-Identifier: GPL-3.0-or-later
# Memory classes and backends. A `MemoryClass` is a name and the `ExecutionConfig` its jobs run under: there is no other budget. A backend runs a group of job
# entries in one class (`run_group`); it never changes a result.
# Method: classes of increasing memory, jobs promoted by the passes; ref: none.

"""
    MemoryClass(name, exec::ExecutionConfig; time = "04:00:00")

The resources of one class of jobs. `exec` is the configuration each job runs under (its `memory`, `seconds`, `workers`, ...); on Slurm `--cpus-per-task` is `exec.workers`, `--mem` is
`exec.memory / 0.85` (the share `ExecutionConfig(:cluster)` takes of an allocation, so the job sees `exec.memory` again) and `--time` is `time` (the whole array task, which runs many jobs).
"""
struct MemoryClass
    name::String
    exec::ExecutionConfig
    time::String
end
MemoryClass(name::AbstractString, exec::ExecutionConfig; time::AbstractString = "04:00:00") = MemoryClass(String(name), exec, String(time))

"The default size above which an item of a shared store is copied to node-local scratch at worker start."
const LOCAL_COPY_THRESHOLD = 64 * MiB

"The memory a class asks of Slurm, in MiB (`--mem`)."
slurm_mem_mib(c::MemoryClass) = cld(round(Int, c.exec.memory / 0.85), MiB)

"The resident size of a job in class `c` above which its worker is killed: 1.5 times the budget."
kill_cap(exec::ExecutionConfig) = round(Int, 1.5 * exec.memory)
"The wall time of a job above which its worker is killed (the job's own limit and a minute of grace), or `Inf`."
kill_seconds(exec::ExecutionConfig) = isfinite(exec.seconds) ? exec.seconds + 60.0 : Inf

"One job waiting to run in a group: the job, its id and the number of the attempt this run will be."
struct GroupEntry
    job::Job
    id::String
    attempt::Int
end

abstract type Backend end

"""
    BatchRun

What the backends share during one `run_batch`: the root directory, whether to print progress, the provenance of the controller, and the flag that says the batch is to stop (an interrupted
job, a warning signal, Ctrl-C).
"""
mutable struct BatchRun
    root::String
    io::IO
    verbose::Bool
    provenance::Dict{String,Any}
    stop::Threads.Atomic{Bool}
end
BatchRun(root; io::IO = stderr, verbose::Bool = false) = BatchRun(String(root), io, verbose, Teocalli.teocalli_provenance(), Threads.Atomic{Bool}(false))

say(br::BatchRun, args...) = br.verbose && (println(br.io, "batch: ", args...); flush(br.io))

control_dir(root::AbstractString) = joinpath(root, "control")
logs_dir(root::AbstractString) = joinpath(root, "logs")

"""
    run_group(backend, br, cls, entries) -> Nothing

Run the `entries` in class `cls`. Their results are the records in `br.root` (`read_record`); a group that was stopped sets `br.stop`.
"""
function run_group end
