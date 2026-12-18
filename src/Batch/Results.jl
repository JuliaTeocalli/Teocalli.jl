# SPDX-License-Identifier: GPL-3.0-or-later
# Results: one JSON file per job, `<root>/results/<id[1:2]>/<id>.json`, written to a temporary file and renamed; finished degrees are streamed to
# `<id>.partial.jsonl` (one fsync'd line each), so a job that is killed keeps them; `finish_attempt!` merges the stream into the job's record.
# Method: write to a temporary file, fsync, rename (atomic on POSIX file systems); append-only JSON lines for the stream; ref: rename(2), fsync(2).

"The JSON value as plain Julia values (`Dict{String,Any}`, `Vector{Any}`, numbers, strings, `nothing`)."
plain(x::JSON3.Object) = Dict{String,Any}(String(k) => plain(v) for (k, v) in pairs(x))
plain(x::JSON3.Array) = Any[plain(v) for v in x]
plain(x::AbstractDict) = Dict{String,Any}(String(k) => plain(v) for (k, v) in x)
plain(x::AbstractVector) = Any[plain(v) for v in x]
plain(x) = x

parse_json(text::AbstractString) = plain(JSON3.read(text))

fsync_io(io::IOStream) = (flush(io); Sys.iswindows() ? ccall(:_commit, Cint, (Cint,), Base.fd(io)) : ccall(:fsync, Cint, (Cint,), Base.fd(io)); nothing)

"Write `text` to `path` through a temporary file in the same directory (fsync'd), then rename it over `path`: a reader sees the old file or the new one, never half of it."
function write_atomic(path::AbstractString, text::AbstractString)
    mkpath(dirname(path))
    tmp = string(path, ".", Teocalli.unique_tmp_suffix())
    open(tmp, "w") do io
        write(io, text)
        fsync_io(io)
    end
    Teocalli.atomic_replace(tmp, path)                 # `mv(...; force = true)` removes the target first: not atomic
    return path
end

result_dir(root::AbstractString, id::AbstractString) = joinpath(root, "results", id[1:2])
record_path(root::AbstractString, id::AbstractString) = joinpath(result_dir(root, id), id * ".json")
partial_path(root::AbstractString, id::AbstractString) = joinpath(result_dir(root, id), id * ".partial.jsonl")

const RECORD_SCHEMA = "teocalli-batch-job/1"

"""
    read_record(root, id) -> Union{Nothing,Dict{String,Any}}

The job's record: `schema`, `id`, `job`, `outcome` (that of the last attempt), `result` (the canonical `to_dict` of the last attempt that returned a result, or `nothing`), `streamed` (the
canonical form of every degree any attempt finished), `attempts` (class, configuration, outcome, cost, provenance, and the cost of each streamed part) and `conflicts` (a degree that two
attempts computed differently). `nothing` when there is none.
"""
function read_record(root::AbstractString, id::AbstractString)
    p = record_path(root, id)
    isfile(p) || return nothing
    return parse_json(read(p, String))
end

new_record(job::Job, id::AbstractString) = Dict{String,Any}("schema" => RECORD_SCHEMA, "id" => String(id), "job" => job_dict(job), "outcome" => nothing, "result" => nothing,
                                                            "streamed" => Dict{String,Any}(), "attempts" => Any[], "conflicts" => Any[])

"The stream of a running job: `write_part!` appends one fsync'd JSON line per finished degree."
mutable struct PartWriter
    io::IOStream
    attempt::Int
end
function PartWriter(root::AbstractString, id::AbstractString, attempt::Integer)
    mkpath(result_dir(root, id))
    return PartWriter(open(partial_path(root, id), "a"), Int(attempt))
end
function write_part!(w::PartWriter, key::AbstractString, canonical, run)
    println(w.io, canonical_json(Dict{String,Any}("attempt" => w.attempt, "key" => String(key), "canonical" => canonical, "run" => run)))
    fsync_io(w.io)
    return nothing
end
Base.close(w::PartWriter) = close(w.io)

"The lines of the stream of job `id` (a torn last line, from a kill in the middle of a write, is skipped)."
function read_partial(root::AbstractString, id::AbstractString)
    p = partial_path(root, id)
    out = Dict{String,Any}[]
    isfile(p) || return out
    for line in eachline(p)
        isempty(strip(line)) && continue
        try
            d = parse_json(line)
            d isa Dict && haskey(d, "key") && haskey(d, "attempt") && push!(out, d)
        catch
        end
    end
    return out
end

part_order(k::AbstractString) = (something(tryparse(Int, k), typemax(Int)), k)

"""
    finish_attempt!(root, job, id, attempt; result = nothing) -> Dict

Close attempt `attempt["attempt"]` of the job: its streamed degrees (the lines of the stream with that attempt number) go into `streamed`, the attempt (with `parts` and `parts_run`) is appended to
`attempts`, `result` (a canonical `to_dict`) replaces the record's if given, `outcome` is the attempt's, and the stream is removed. A degree that an earlier attempt streamed and this one computed
differently is recorded in `conflicts` and makes the outcome `inconsistent`. Closing an attempt twice (the worker did it, and the controller then too) changes nothing the second time.
"""
function finish_attempt!(root::AbstractString, job::Job, id::AbstractString, attempt::AbstractDict; result = nothing)
    rec = something(read_record(root, id), new_record(job, id))
    n = attempt["attempt"]
    if any(a -> a["attempt"] == n, rec["attempts"])
        isfile(partial_path(root, id)) && rm(partial_path(root, id); force = true)
        return rec
    end
    att = Dict{String,Any}(String(k) => v for (k, v) in attempt)
    streamed = rec["streamed"]
    parts_run = Dict{String,Any}()
    conflicts = 0
    for l in read_partial(root, id)
        l["attempt"] == n || continue
        k = l["key"]
        parts_run[k] = l["run"]
        if haskey(streamed, k) && streamed[k] != l["canonical"]
            push!(rec["conflicts"], Dict{String,Any}("key" => k, "attempt" => n, "earlier" => streamed[k], "now" => l["canonical"]))
            conflicts += 1
        else
            streamed[k] = l["canonical"]
        end
    end
    att["parts"] = sort!(collect(keys(parts_run)); by = part_order)
    att["parts_run"] = parts_run
    push!(rec["attempts"], att)
    result === nothing || (rec["result"] = result)
    rec["outcome"] = conflicts > 0 ? "inconsistent" : att["outcome"]
    write_atomic(record_path(root, id), canonical_json(rec))
    rm(partial_path(root, id); force = true)
    return rec
end

"The number of the next attempt of job `id`: one more than the attempts in its record."
next_attempt(root::AbstractString, id::AbstractString) = (r = read_record(root, id); r === nothing ? 1 : length(r["attempts"]) + 1)

"""
    absorb_orphan!(root, job, id) -> Bool

A stream with no attempt closed over it is what a killed controller and worker leave behind: close it as an attempt with the outcome `crashed` (its degrees are kept). True if there was one.
"""
function absorb_orphan!(root::AbstractString, job::Job, id::AbstractString)
    lines = read_partial(root, id)
    if isempty(lines)
        isfile(partial_path(root, id)) && rm(partial_path(root, id); force = true)
        return false
    end
    n = next_attempt(root, id)
    if all(l -> l["attempt"] < n, lines)          # the attempt was closed (its record is written) and only the removal of the stream was missed
        rm(partial_path(root, id); force = true)
        return false
    end
    cls = (r = read_record(root, id); r === nothing || isempty(r["attempts"]) ? "" : String(last(r["attempts"])["class"]))
    for l in lines                        # the stream belongs to the attempt that was running: renumber it to the next one
        l["attempt"] = n
    end
    open(partial_path(root, id), "w") do io
        for l in lines
            println(io, canonical_json(l))
        end
        fsync_io(io)
    end
    finish_attempt!(root, job, id, Dict{String,Any}("attempt" => n, "class" => cls, "outcome" => "crashed", "seconds" => nothing, "peak_rss_bytes" => nothing,
                                                   "message" => "the run ended without a record (the controller or the worker was killed); its streamed degrees are kept"))
    return true
end
