# SPDX-License-Identifier: GPL-3.0-or-later
# The `local` backend: a pool of warm worker processes on one machine, each running the jobs of its class one after another. It is the laptop path, and it is what
# runs inside one cluster allocation to pack jobs onto a node. A job that runs out of memory takes down only its own worker, which is replaced.
# Method: one controller task per worker slot, a JSON-lines pipe to each worker, a resident-size watch every quarter second; ref: none.

"""
    LocalBackend(; workers = 1, threads = nothing, max_jobs = 50, restart_rss = 0.5, julia_flags = String[], project = nothing, env = Dict(), preload = nothing, local_copy_threshold = 64 MiB)

A pool of `workers` warm worker processes. Each runs jobs of the class it is started for with `threads` Julia threads (default: the class's `exec.workers`) and `--heap-size-hint` equal to the class's memory.
A worker is replaced after `max_jobs` jobs, after a job that left its resident size above `restart_rss` times the class's memory (the system keeps freed memory resident on some platforms), and after any
crash or kill. `project` is the Julia project of the workers (default: the controller's), `julia_flags` extra flags, `env` extra environment variables, `preload` a file each worker includes first (it may
register invariants and constructors, see `register_invariant!`).
"""
Base.@kwdef struct LocalBackend <: Backend
    workers::Int = 1
    threads::Union{Nothing,Int} = nothing
    max_jobs::Int = 50
    restart_rss::Float64 = 0.5
    julia_flags::Vector{String} = String[]
    project::Union{Nothing,String} = nothing
    env::Dict{String,String} = Dict{String,String}()
    preload::Union{Nothing,String} = nothing
    local_copy_threshold::Int = LOCAL_COPY_THRESHOLD
end

"The configuration of a job in class `cls` on this backend (`threads` replaces the class's `workers`)."
effective_exec(b::LocalBackend, cls::MemoryClass) = b.threads === nothing ? cls.exec : with_fields(cls.exec; workers = b.threads)

"The command of a worker: a fresh Julia (the flags of this one: optimisation level and so on), `threads` threads and one interactive thread, as many GC threads as threads (at 8 threads the GC time of M(Z/5,2) pi_6 is 54 s with one GC thread, 17.6 s with the Julia default of threads/2 and 12 s with eight), a heap hint of `memory` bytes. `flags` come last, so they can override."
function worker_command(; project, threads::Integer, memory::Integer, flags = String[], julia::Cmd = Base.julia_cmd())
    hint = string(max(cld(memory, MiB), 64), "M")
    return `$julia --project=$project --startup-file=no -t $(threads),1 --gcthreads=$threads --heap-size-hint=$hint $flags -e "using Teocalli; Teocalli.Batch.worker_main()"`
end

mutable struct WorkerHandle
    proc::Base.Process
    pid::Int
    events::Channel{Dict{String,Any}}
    reader::Task
    log::IOStream
    jobs_run::Int
    class::String
    stopped::Bool
end

send(w::WorkerHandle, d::AbstractDict) = (println(w.proc, canonical_json(d)); flush(w.proc))

function start_worker(b::LocalBackend, br::BatchRun, cls::MemoryClass, slot::Integer; cancel_file::AbstractString, env = Dict{String,String}())
    exec = effective_exec(b, cls)
    mkpath(logs_dir(br.root)); mkpath(control_dir(br.root))
    log = open(joinpath(logs_dir(br.root), string("worker-", getpid(), "-", cls.name, "-", slot, ".log")), "a")
    project = b.project === nothing ? something(Base.active_project(), "@.") : b.project
    cmd = worker_command(; project, threads = exec.workers, memory = exec.memory, flags = b.julia_flags)
    vars = Pair{String,String}["TEOCALLI_CANCEL_FILE" => String(cancel_file)]
    b.preload === nothing || push!(vars, "TEOCALLI_BATCH_PRELOAD" => b.preload)
    if exec.store !== nothing && exec.store_mode === :readonly                           # a shared store for compute jobs: staged to local scratch at worker start
        push!(vars, "TEOCALLI_SHARED_STORE" => exec.store, "TEOCALLI_LOCAL_COPY_THRESHOLD" => string(b.local_copy_threshold))
    end
    for (k, v) in b.env; push!(vars, k => v); end
    for (k, v) in env; push!(vars, k => v); end
    proc = open(pipeline(addenv(cmd, vars...); stderr = log), "r+")
    events = Channel{Dict{String,Any}}(Inf)
    reader = @async begin
        try
            while !eof(proc.out)
                line = readline(proc.out)
                d = try parse_json(line) catch; nothing end
                if d isa Dict && haskey(d, "event")
                    put!(events, d)
                else
                    println(log, "stdout: ", line); flush(log)
                end
            end
        catch
        end
        put!(events, Dict{String,Any}("event" => "eof"))
    end
    w = WorkerHandle(proc, getpid(proc), events, reader, log, 0, cls.name, false)
    ev = next_event(w, 600.0)                                   # the worker prints "ready" once Teocalli is loaded
    (ev !== nothing && ev["event"] == "ready") || (kill_worker!(w); error("a batch worker did not start (see $(log.name)): ", ev === nothing ? "no answer in 600 s" : ev["event"]))
    return w
end

function next_event(w::WorkerHandle, seconds::Real)
    isready(w.events) || timedwait(() -> isready(w.events), Float64(seconds); pollint = 0.02)
    return isready(w.events) ? take!(w.events) : nothing
end

worker_alive(w::WorkerHandle) = Base.process_running(w.proc)

function kill_worker!(w::WorkerHandle)
    worker_alive(w) && try kill(w.proc, Base.SIGKILL) catch end
    try wait(w.proc) catch end
    try close(w.log) catch end
    return nothing
end

"End a worker politely (`quit`, then the end of its input), or kill it after `grace` seconds."
function stop_worker!(w::WorkerHandle; grace::Real = 15.0)
    if worker_alive(w)
        try send(w, Dict{String,Any}("cmd" => "quit")); close(w.proc.in) catch end
        timedwait(() -> !worker_alive(w), Float64(grace); pollint = 0.05)
    end
    kill_worker!(w)
end

"""
    run_on_worker!(w, br, e, cls, exec, provenance) -> NamedTuple

Send entry `e` to the worker and wait for its answer, watching its resident size and time. `(kind, outcome, seconds, peak_rss, message)` where `kind` is `:done` (the worker closed the attempt), `:killed`,
`:crashed`, `:error` (the worker could not run the job at all) or `:stopped` (the worker was asked to stop before it ran the job). The controller closes the attempt itself unless `kind` is `:done`.
"""
function run_on_worker!(w::WorkerHandle, br::BatchRun, e::GroupEntry, cls::MemoryClass, exec::ExecutionConfig)
    t0 = time()
    peak = 0
    try
        send(w, Dict{String,Any}("cmd" => "job", "id" => e.id, "attempt" => e.attempt, "class" => cls.name, "exec" => to_dict(exec), "root" => br.root, "job" => job_dict(e.job)))
    catch
        return (; kind = :crashed, outcome = "crashed", seconds = time() - t0, peak_rss = peak, message = "the worker was gone when the job was sent")
    end
    cap = kill_cap(exec); tmax = kill_seconds(exec)
    while true
        ev = next_event(w, 0.25)
        rss = Teocalli.process_rss(w.pid)
        peak = max(peak, rss)
        if ev !== nothing
            kind = ev["event"]
            if kind == "done" && get(ev, "id", "") == e.id
                return (; kind = :done, outcome = String(ev["outcome"]), seconds = Float64(ev["seconds"]), peak_rss = max(peak, Int(ev["peak_rss_bytes"])), message = "")
            elseif kind == "error"
                return (; kind = :error, outcome = "error", seconds = time() - t0, peak_rss = peak, message = String(get(ev, "message", "")))
            elseif kind == "stopped"
                return (; kind = :stopped, outcome = "stopped", seconds = time() - t0, peak_rss = peak, message = "")
            elseif kind == "eof"
                return (; kind = :crashed, outcome = "crashed", seconds = time() - t0, peak_rss = peak, message = "the worker ended during the job (exit code $(Base.process_exited(w.proc) ? w.proc.exitcode : "?"), signal $(w.proc.termsignal)); see $(w.log.name)")
            end
            continue
        end
        if rss > cap
            kill_worker!(w)
            return (; kind = :killed, outcome = "killed(memory)", seconds = time() - t0, peak_rss = peak, message = "the worker's resident size $(round(rss / 2^30; digits = 2)) GiB passed $(round(cap / 2^30; digits = 2)) GiB (1.5 x the memory of class $(cls.name)) and it was killed")
        elseif time() - t0 > tmax
            kill_worker!(w)
            return (; kind = :killed, outcome = "killed(time)", seconds = time() - t0, peak_rss = peak, message = "the job ran $(round(time() - t0; digits = 1)) s, past its limit of $(exec.seconds) s and a minute of grace, and the worker was killed")
        elseif !worker_alive(w) && !isready(w.events)
            sleep(0.1)                                                   # let the reader see the end of the pipe
            isready(w.events) || return (; kind = :crashed, outcome = "crashed", seconds = time() - t0, peak_rss = peak, message = "the worker ended during the job; see $(w.log.name)")
        end
    end
end

"Close the attempt of an entry whose worker could not (killed, crashed, an error before the job ran)."
function close_failed!(br::BatchRun, e::GroupEntry, cls::MemoryClass, exec::ExecutionConfig, r, pid)
    finish_attempt!(br.root, e.job, e.id, Dict{String,Any}("attempt" => e.attempt, "class" => cls.name, "exec" => to_dict(exec), "outcome" => r.outcome, "seconds" => r.seconds,
                                                          "peak_rss_bytes" => r.peak_rss, "memory_measure" => Teocalli.memory_measure(), "provenance" => br.provenance, "worker_pid" => pid, "message" => r.message))
end

"""
    run_entries!(br, entries, cls, exec, start, opts) -> Nothing

The loop of one worker slot: take entries from `entries` (a `Channel`), run each on a warm worker started by `start()`, replace the worker when it was killed or has run `opts.max_jobs` jobs or holds more
than `opts.restart_rss` times the memory; stop taking entries when the batch is to stop. Used by the local backend (one task per slot) and by a Slurm array task (one slot).
"""
function run_entries!(br::BatchRun, entries::Channel{GroupEntry}, cls::MemoryClass, exec::ExecutionConfig, start::Function, opts)
    w = nothing
    try
        for e in entries
            br.stop[] && break
            (w === nothing || !worker_alive(w)) && (w = start())
            say(br, "job ", e.id[1:10], " attempt ", e.attempt, " in class ", cls.name, " on worker ", w.pid)
            r = run_on_worker!(w, br, e, cls, exec)
            w.jobs_run += 1
            if r.kind === :stopped
                br.stop[] = true
                break
            end
            r.kind === :done || close_failed!(br, e, cls, exec, r, w.pid)
            say(br, "job ", e.id[1:10], " ", r.outcome, " (", round(r.seconds; digits = 1), " s, peak ", round(r.peak_rss / 2^30; digits = 2), " GiB)")
            r.outcome == "interrupted" && (br.stop[] = true)
            if r.kind !== :done || w.jobs_run >= opts.max_jobs || Teocalli.process_rss(w.pid) > opts.restart_rss * exec.memory
                stop_worker!(w); w = nothing
            end
        end
    finally
        w === nothing || stop_worker!(w)
    end
    return nothing
end

function run_group(b::LocalBackend, br::BatchRun, cls::MemoryClass, entries::Vector{GroupEntry})
    isempty(entries) && return nothing
    exec = effective_exec(b, cls)
    queue = Channel{GroupEntry}(length(entries))
    for e in entries                                    # in the order given (run_batch gives them in the order of their ids)
        put!(queue, e)
    end
    close(queue)
    cancel_file = joinpath(control_dir(br.root), string("cancel.local-", getpid()))
    mkpath(control_dir(br.root)); rm(cancel_file; force = true)
    nslots = min(b.workers, length(entries))
    tasks = Task[]
    for slot in 1:nslots
        push!(tasks, @async run_entries!(br, queue, cls, exec, () -> start_worker(b, br, cls, slot; cancel_file), b))
    end
    try
        foreach(wait, tasks)
    catch e
        if e isa InterruptException
            br.stop[] = true
            touch(cancel_file)                              # the workers stop their jobs as `interrupted`
            for t in tasks
                try wait(t) catch end
            end
        else
            rethrow()
        end
    finally
        rm(cancel_file; force = true)
    end
    return nothing
end
