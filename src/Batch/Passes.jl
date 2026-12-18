# SPDX-License-Identifier: GPL-3.0-or-later
# Passes, memory prediction and resume, and `run_batch`, which drives a backend through them.
#   Pass 1 runs every pending job in the smallest class. A job that ended `over_budget(memory)` or `killed(memory)` goes to the next class (pass 2), and what is still left to the largest (pass 3).
#   A time stop is never retried in a larger memory class. A crashed job is retried in its class `crash_retries` times, then promoted like a memory stop.
#   Prediction: from the resident size of the degrees a job streamed (the last three), fit log(peak) against the degree, extrapolate to the next degree and send the job to the smallest class that covers it,
#   instead of failing upward through the passes.
#   Resume: a rerun on the same root skips a `complete` job and any job that already ended for a reason a rerun cannot change (a memory stop in the largest class, a time stop, a limitation, an overflow,
#   an error); it runs the others again. A rerun does not continue from the last streamed degree: there is no tower checkpoint, so a rerun of a job rebuilds the tower from
#   degree 2; the degrees an earlier attempt finished stay in the record (`streamed`), and a degree that the rerun computes differently is recorded as a conflict (outcome `inconsistent`).
# Method: classes of increasing memory with promotion on a memory stop, log-linear extrapolation of the resident size per degree; ref: none.

"Outcomes after which a job is retried in a bigger class."
const MEMORY_STOPS = ("over_budget(memory)", "killed(memory)")
"Outcomes of a run that died without a verdict."
const CRASHES = ("crashed", "lost")

"The class the next retry goes to from class `ci` of `n`: the second class after the first, the largest after that."
promote(ci::Integer, n::Integer) = ci <= 1 ? min(2, n) : n

"""
    predict_peak(points, k) -> Union{Nothing,Float64}

`points` are `(degree, peak resident bytes)`. The fit `log(peak) = a + b degree` by least squares over the last three degrees, evaluated at `k`; `nothing` with fewer than two distinct degrees.
"""
function predict_peak(points::AbstractVector{<:Tuple{Integer,Real}}, k::Integer)
    pts = sort(unique(first.(points)))
    length(pts) >= 2 || return nothing
    use = pts[max(1, end - 2):end]
    byk = Dict(d => Float64(maximum(p for (dd, p) in points if dd == d)) for d in use)
    xs = Float64.(use); ys = [log(max(byk[d], 1.0)) for d in use]
    mx = sum(xs) / length(xs); my = sum(ys) / length(ys)
    sxx = sum((x - mx)^2 for x in xs)
    b = sum((x - mx) * (y - my) for (x, y) in zip(xs, ys)) / sxx
    return exp(my + b * (k - mx))
end

"The `(degree, peak resident bytes)` of the degrees a record's attempts streamed."
function degree_peaks(rec::AbstractDict)
    pts = Tuple{Int,Float64}[]
    for a in rec["attempts"], (k, run) in a["parts_run"]
        d = tryparse(Int, k)
        d === nothing && continue
        c = get(run, "cost", nothing)
        c isa AbstractDict && get(c, "peak_rss_bytes", nothing) isa Real && push!(pts, (d, Float64(c["peak_rss_bytes"])))
    end
    return pts
end

"What a class can hold: the resident size at which a job in it stops, `memory_fraction x memory`."
capacity(c::MemoryClass) = c.exec.memory_fraction * c.exec.memory

"""
    predicted_class(rec, classes; safety = 1.2) -> Int

The smallest class whose capacity covers `safety` times the predicted peak of the degree after the last one the record streamed (the largest class if none does, the first if there is nothing to predict from).
"""
function predicted_class(rec::AbstractDict, classes::AbstractVector{MemoryClass}; safety::Real = 1.2)
    pts = degree_peaks(rec)
    isempty(pts) && return 1
    p = predict_peak(pts, maximum(first, pts) + 1)
    p === nothing && return 1
    i = findfirst(c -> capacity(c) >= safety * p, classes)
    return i === nothing ? length(classes) : i
end

"""
    next_class(rec, classes; crashes = 0, crash_retries = 1, predict = true) -> Union{Nothing,Int}

Where a job with record `rec` (`nothing`: not run yet) runs next: the index of a class, or `nothing` if it is finished (see the header for the rules). `crashes` is the number of crashed attempts of the job
in this call of `run_batch`.
"""
function next_class(rec, classes::AbstractVector{MemoryClass}; crashes::Integer = 0, crash_retries::Integer = 1, predict::Bool = true)
    n = length(classes)
    (rec === nothing || rec["outcome"] === nothing) && return 1
    out = String(rec["outcome"])
    out == "complete" && return nothing
    last = rec["attempts"][end]
    ci = something(findfirst(c -> c.name == last["class"], classes), 1)
    jump = predict ? predicted_class(rec, classes) : 1
    if out in MEMORY_STOPS
        return ci >= n ? nothing : max(promote(ci, n), jump)
    elseif out in CRASHES
        crashes <= crash_retries && return max(ci, jump)
        return ci >= n ? nothing : max(promote(ci, n), jump)
    elseif out == "interrupted"
        return max(ci, jump)
    end
    return nothing                                           # over_budget(time), killed(time), limitation, overflow, not_computed, error, inconsistent: a rerun would end the same way
end

"What one pass did: the classes it ran, how many jobs, and the outcome counts of the attempts it made."
struct PassSummary
    index::Int
    classes::Vector{String}
    jobs::Int
    counts::Dict{String,Int}
end

"""
    BatchSummary

The outcome of a `run_batch`: the `root`, the job ids in the order of the list, the outcome of each (`outcomes`: that of its last attempt, `not_run` if none), the `passes`, how many jobs were already
complete (`skipped`), and whether the batch was `stopped` (a warning signal, Ctrl-C) before it finished.
"""
struct BatchSummary
    root::String
    ids::Vector{String}
    outcomes::Dict{String,String}
    passes::Vector{PassSummary}
    skipped::Int
    stopped::Bool
end

function to_dict(s::BatchSummary)
    counts = Dict{String,Int}()
    for o in values(s.outcomes); counts[o] = get(counts, o, 0) + 1; end
    return Dict{String,Any}("schema" => "teocalli-batch-summary/1", "jobs" => length(s.ids), "outcomes" => counts, "skipped" => s.skipped, "stopped" => s.stopped,
                            "passes" => Any[Dict{String,Any}("pass" => p.index, "classes" => p.classes, "jobs" => p.jobs, "counts" => p.counts) for p in s.passes])
end

function Base.show(io::IO, ::MIME"text/plain", s::BatchSummary)
    counts = Dict{String,Int}()
    for o in values(s.outcomes); counts[o] = get(counts, o, 0) + 1; end
    println(io, "BatchSummary: ", length(s.ids), " jobs in ", s.root, s.stopped ? " (stopped before the end)" : "")
    println(io, "  final: ", join(("$o: $c" for (o, c) in sort!(collect(counts))), ", "), s.skipped > 0 ? " ($(s.skipped) were complete already)" : "")
    for p in s.passes
        println(io, "  pass ", p.index, " (class ", join(p.classes, ", "), "; ", p.jobs, " jobs): ", join(("$o: $c" for (o, c) in sort!(collect(p.counts))), ", "))
    end
end
Base.show(io::IO, s::BatchSummary) = print(io, "BatchSummary(", length(s.ids), " jobs, ", length(s.passes), " passes", s.stopped ? ", stopped" : "", ")")

default_batch_root() = Teocalli.batch_scratch_dir()

"""
    run_batch(jobs; backend = LocalBackend(), classes = nothing, exec = nothing, root = nothing, crash_retries = 1, predict = true, verbose = false) -> BatchSummary

Run `jobs` (a list of `Job`) on `backend` and write one result file per job under `root` (default: a scratch directory of Teocalli), through the passes described in the header of this file.
`store` is a shared store directory (see `build_store_pass`): the jobs get it read-only, with its large items staged to node-local scratch by each worker. `classes` are the memory classes (`MemoryClass`) from smallest to largest, or the classes of the backend's config file; `exec` alone is one class `default` with that configuration
(`ExecutionConfig()` if neither is given). A rerun with the same `root` resumes. Duplicate jobs are run once. The results do not depend on the backend, the worker count or the order of the list.
"""
function run_batch(jobs::AbstractVector{Job}; backend::Backend = LocalBackend(), classes::Union{Nothing,AbstractVector{MemoryClass}} = nothing, exec::Union{Nothing,ExecutionConfig} = nothing,
                   root::Union{Nothing,AbstractString} = nothing, crash_retries::Integer = 1, predict::Bool = true, store::Union{Nothing,AbstractString} = nothing, verbose::Bool = false, io::IO = stderr)
    classes = classes !== nothing ? collect(classes) : backend_classes(backend) !== nothing ? backend_classes(backend) : [MemoryClass("default", exec === nothing ? ExecutionConfig() : exec)]
    isempty(classes) && throw(ArgumentError("run_batch: no memory classes"))
    store === nothing || (classes = with_store(classes, store, :readonly))
    length(unique(c.name for c in classes)) == length(classes) || throw(ArgumentError("run_batch: the class names $(join((c.name for c in classes), ", ")) are not distinct"))
    root = String(root === nothing ? default_batch_root() : root)
    mkpath(root)
    br = BatchRun(root; io, verbose)
    byid = Dict{String,Job}()
    order = String[]
    for j in jobs
        id = job_id(j)
        haskey(byid, id) || (byid[id] = j; push!(order, id))
    end
    ids = sort(order)                                               # the order of dispatch: by id, whatever the order of the list
    crashes = Dict{String,Int}(id => 0 for id in ids)
    state = Dict{String,Union{Nothing,Int}}()
    skipped = 0
    for id in ids
        absorb_orphan!(root, byid[id], id)
        rec = read_record(root, id)
        state[id] = next_class(rec, classes; crashes = 0, crash_retries, predict)
        rec !== nothing && rec["outcome"] == "complete" && (skipped += 1)
    end
    passes = PassSummary[]
    guard = 0
    try
        while !br.stop[]
            todo = [(id, state[id]) for id in ids if state[id] !== nothing]
            isempty(todo) && break
            (guard += 1) > 3 + 2 * length(classes) + crash_retries + 2 && break              # a safety net: no job runs more often than the rules allow
            counts = Dict{String,Int}()
            ran = Dict{String,Int}()
            for ci in sort!(unique(last.(todo)))
                entries = GroupEntry[]
                for (id, c) in todo
                    c == ci || continue
                    absorb_orphan!(root, byid[id], id)
                    e = GroupEntry(byid[id], id, next_attempt(root, id))
                    ran[id] = e.attempt
                    push!(entries, e)
                end
                say(br, "pass ", length(passes) + 1, ": ", length(entries), " jobs in class ", classes[ci].name)
                run_group(backend, br, classes[ci], entries)
                br.stop[] && break
            end
            for (id, ci) in todo
                haskey(ran, id) || continue
                absorb_orphan!(root, byid[id], id)
                rec = read_record(root, id)
                made = rec !== nothing && length(rec["attempts"]) >= ran[id]
                if !made && !br.stop[]                                                         # the run ended without an attempt for this job (a Slurm task died before it)
                    finish_attempt!(root, byid[id], id, Dict{String,Any}("attempt" => ran[id], "class" => classes[ci].name, "outcome" => "lost", "seconds" => nothing, "peak_rss_bytes" => nothing,
                                                                        "message" => "the backend ended without running this job (a task of the array died before it)"))
                    rec = read_record(root, id); made = true
                end
                made || continue
                out = String(rec["outcome"])
                counts[out] = get(counts, out, 0) + 1
                out in CRASHES && (crashes[id] += 1)
                state[id] = next_class(rec, classes; crashes = crashes[id], crash_retries, predict)
                # an interrupted job ends the batch (the stop flag is set); the others are decided by the rules
            end
            push!(passes, PassSummary(length(passes) + 1, [classes[ci].name for ci in sort!(unique(last.(todo)))], length(todo), counts))
        end
    catch e
        e isa InterruptException || rethrow()
        br.stop[] = true
    end
    outcomes = Dict{String,String}()
    for id in order
        rec = read_record(root, id)
        outcomes[id] = rec === nothing || rec["outcome"] === nothing ? "not_run" : String(rec["outcome"])
    end
    return BatchSummary(root, order, outcomes, passes, skipped, br.stop[])
end
run_batch(jobs; kw...) = run_batch(collect(Job, jobs); kw...)
