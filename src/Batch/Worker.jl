# SPDX-License-Identifier: GPL-3.0-or-later
# The worker process:`julia -e 'using Teocalli; Teocalli.Batch.worker_main()'` reads one JSON object per line from its standard input and answers on its standard output.
#   in:  {"cmd":"job","id","attempt","class","exec":<to_dict of an ExecutionConfig>,"root","job":<job_dict>}   {"cmd":"quit"}
#   out: {"event":"ready","pid",...}  {"event":"done","id","outcome","seconds","peak_rss_bytes"}  {"event":"error","id","message"}  {"event":"stopped"}
# A warm worker runs many jobs one after another. It stops a job (as `interrupted`, its finished degrees kept) when its standard input reaches the end (the controller is gone) or when the file named
# by the environment variable TEOCALLI_CANCEL_FILE appears (the Slurm warning signal, through the batch script's trap). The budget of a job is the `exec` it is sent: nothing else bounds it here.
# Method: cooperative cancellation (`request_cancel!`, Budget.jl) triggered from a task on the interactive thread pool; ref: none.

"""
    execute_job!(root, job, id, attempt, class_name, exec; provenance) -> NamedTuple

Run `job` under `exec` in this process, streaming each finished degree to its partial file, and close the attempt in the job's record (`finish_attempt!`). Returns `(outcome, seconds, peak_rss_bytes)`.
An exception inside the invariant is the outcome `error` (with the message in the attempt); Ctrl-C is `interrupted`.
"""
function execute_job!(root::AbstractString, job::Job, id::AbstractString, attempt::Integer, class_name::AbstractString, exec::ExecutionConfig; provenance = Teocalli.teocalli_provenance(),
                      record_exec::ExecutionConfig = exec, extra::AbstractDict = Dict{String,Any}())
    spec = INVARIANTS[job.invariant]
    writer = PartWriter(root, id, attempt)
    t0 = time_ns()
    Teocalli.reset_peak_memory!()
    outcome = "error"; result = nothing; message = ""
    try
        r = Base.invokelatest(spec.run, job.input, job.kwargs, RunContext(exec, (k, c, run) -> write_part!(writer, k, c, run), provenance))     # invokelatest: a function registered after this one was compiled
        outcome = Base.invokelatest(spec.outcome, r)
        result = Base.invokelatest(spec.to_dict, r)
    catch e
        if e isa InterruptException
            outcome = "interrupted"
        else
            outcome = "error"
            message = first(sprint(showerror, e, catch_backtrace()), 4000)
        end
    finally
        close(writer)
    end
    seconds = (time_ns() - t0) / 1e9
    peak = Teocalli.peak_memory()
    finish_attempt!(root, job, id, Dict{String,Any}("attempt" => Int(attempt), "class" => String(class_name), "exec" => to_dict(record_exec), "outcome" => outcome, "seconds" => seconds,
                                                   "peak_rss_bytes" => peak, "memory_measure" => Teocalli.memory_measure(), "provenance" => provenance, "worker_pid" => getpid(), "message" => message, extra...); result)
    return (; outcome, seconds, peak_rss_bytes = peak)
end

"""
    worker_main(; input = stdin, output = stdout)

The loop of a worker process (see the header of this file for the protocol). A file named by the environment variable `TEOCALLI_BATCH_PRELOAD` is included first (it may register invariants and
constructors); a file named by `TEOCALLI_CANCEL_FILE` is watched. Anything on the standard output that is not a JSON event is ignored by the controller.
"""
function worker_main(; input::IO = stdin, output::IO = stdout)
    preload = get(ENV, "TEOCALLI_BATCH_PRELOAD", "")
    isempty(preload) || Base.include(Main, preload)
    cancel_file = get(ENV, "TEOCALLI_CANCEL_FILE", "")
    cmds = Channel{Dict{String,Any}}(Inf)
    stop = Threads.Atomic{Bool}(false)
    outlock = ReentrantLock()
    emit(d::AbstractDict) = lock(outlock) do
        try
            println(output, canonical_json(d))
            flush(output)
        catch                                       # the controller is gone (closed pipe): the record is written already, there is nobody to tell
        end
    end
    Threads.@spawn :interactive begin
        try
            while !eof(input)
                line = readline(input)
                isempty(strip(line)) && continue
                put!(cmds, parse_json(line))
            end
        catch
        end
        stop[] = true
        Teocalli.request_cancel!()                       # the controller is gone: stop the job that is running
        put!(cmds, Dict{String,Any}("cmd" => "quit"))
    end
    Teocalli.CANCEL_FILE[] = String(cancel_file)         # also polled by the check points of the job (Budget.jl): the task below is not served while the job computes
    isempty(cancel_file) || Threads.@spawn :interactive begin
        while !stop[]
            if isfile(cancel_file)
                stop[] = true
                Teocalli.request_cancel!()
                break
            end
            sleep(0.2)
        end
    end
    provenance = Teocalli.teocalli_provenance()
    shared_store = get(ENV, "TEOCALLI_SHARED_STORE", "")
    local_store = stage_worker_store!()                      # large items of the shared store are copied to node-local scratch once, here
    emit(Dict{String,Any}("event" => "ready", "pid" => getpid(), "julia" => string(VERSION), "threads" => Threads.nthreads()))
    while true
        cmd = take!(cmds)
        c = get(cmd, "cmd", "")
        c == "quit" && break
        if c != "job"
            emit(Dict{String,Any}("event" => "error", "message" => "unknown command $(repr(c))"))
            continue
        end
        id = String(cmd["id"])
        if stop[]
            emit(Dict{String,Any}("event" => "stopped", "id" => id))
            break
        end
        try
            job = job_from_dict(cmd["job"])
            configured = ExecutionConfig(cmd["exec"]); exec = configured
            staged = local_store !== nothing && exec.store == shared_store
            staged && (exec = with_fields(exec; store = local_store))                          # the jobs read the local copy; the record keeps the configured store
            info = execute_job!(String(cmd["root"]), job, id, Int(cmd["attempt"]), String(cmd["class"]), exec; provenance, record_exec = configured, extra = staged ? Dict{String,Any}("local_store" => local_store) : Dict{String,Any}())
            GC.gc()
            Teocalli.trim_memory!()
            emit(Dict{String,Any}("event" => "done", "id" => id, "outcome" => info.outcome, "seconds" => info.seconds, "peak_rss_bytes" => info.peak_rss_bytes))
        catch e
            emit(Dict{String,Any}("event" => "error", "id" => id, "message" => first(sprint(showerror, e, catch_backtrace()), 4000)))
        end
        if stop[]
            emit(Dict{String,Any}("event" => "stopped", "id" => id))
            break
        end
    end
    return nothing
end
