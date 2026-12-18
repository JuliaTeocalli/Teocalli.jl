# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch worker processes: a worker is a separate process that runs many jobs, a job that crashes, runs out of memory or is cancelled affects only itself,
# warm and cold workers give the same bytes. These start real Julia processes (at most one at a time).
using Test
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, sphere, ExecutionConfig, GiB, MiB
using Teocalli.Batch: Job, ConstructorInput, job_id, constructor_job, read_record, LocalBackend, MemoryClass, BatchRun, GroupEntry, run_group, partial_path, next_attempt

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)
entry(root, job) = (id = job_id(job); GroupEntry(job, id, next_attempt(root, id)))

@testset "batch workers" begin
    mktempdir() do root
        small = MemoryClass("small", ExecutionConfig(; memory = 1GiB, workers = 1))
        br = BatchRun(root)
        be = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD)       # a 1 GiB class: the worker alone holds 0.55 GiB
        pid(rec, n = 1) = rec["attempts"][n]["worker_pid"]

        # one warm worker runs several jobs in turn; a job that exits takes down only the worker, which is replaced; a job that grows is killed at 1.5 x the memory and the next one runs
        ok1 = probe(parts = 3, tag = "a"); ok2 = probe(parts = 2, tag = "b"); crash = probe(parts = 4, mode = :crash); ok3 = probe(parts = 2, tag = "c"); fail = probe(parts = 2, mode = :fail)
        bloat = probe(parts = 1, mode = :bloat); ok4 = probe(parts = 1, tag = "d")
        jobs = [ok1, ok2, crash, ok3, fail, bloat, ok4]
        es = [entry(root, j) for j in jobs]
        t = @elapsed run_group(be, br, small, es)
        @info "worker test: 7 jobs in $(round(t; digits = 1)) s"
        rec = Dict(j => read_record(root, job_id(j)) for j in jobs)
        @test all(rec[j]["outcome"] == "complete" for j in (ok1, ok2, ok3, ok4))
        @test pid(rec[ok1]) == pid(rec[ok2]) && pid(rec[ok1]) != getpid()                                      # warm: the same process
        @test rec[ok1]["streamed"]["3"]["value"] == 9 && rec[ok1]["result"] == Dict("parts" => 3) && rec[ok1]["attempts"][1]["parts"] == ["1", "2", "3"]
        @test rec[crash]["outcome"] == "crashed" && sort(collect(keys(rec[crash]["streamed"]))) == ["1", "2"] && occursin("worker", rec[crash]["attempts"][1]["message"])
        @test pid(rec[ok3]) != pid(rec[ok2])                                                                  # a new worker after the crash
        @test rec[fail]["outcome"] == "error" && occursin("failed on purpose", rec[fail]["attempts"][1]["message"]) && collect(keys(rec[fail]["streamed"])) == ["1"]
        @test rec[bloat]["outcome"] == "killed(memory)" && occursin("1.5 x the memory", rec[bloat]["attempts"][1]["message"]) && rec[bloat]["attempts"][1]["peak_rss_bytes"] > 1.4 * GiB
        @test pid(rec[ok4]) != pid(rec[bloat]) && !any(isfile(partial_path(root, job_id(j))) for j in jobs)
        @test !br.stop[]

        # a worker is replaced after max_jobs jobs
        be1 = LocalBackend(; workers = 1, max_jobs = 1, restart_rss = 0.9, preload = PRELOAD)
        a = probe(parts = 1, tag = "x"); b = probe(parts = 1, tag = "y")
        run_group(be1, br, small, [entry(root, a), entry(root, b)])
        @test pid(read_record(root, job_id(a))) != pid(read_record(root, job_id(b)))

        # cancellation: the cancel file of the worker, and the end of the controller's pipe, stop a job as `interrupted` with its parts kept
        h1 = probe(parts = 2, mode = :hang, nap = 0.1)
        cancel = joinpath(root, "control", "cancel.local-$(getpid())")
        stopper = @async begin
            while !isfile(joinpath(root, "results", job_id(h1)[1:2], job_id(h1) * ".partial.jsonl")); sleep(0.1); end
            sleep(0.5); touch(cancel)
        end
        run_group(be, br, small, [entry(root, h1), entry(root, probe(parts = 1, tag = "never"))])
        r = read_record(root, job_id(h1))
        @test r["outcome"] == "interrupted" && sort(collect(keys(r["streamed"]))) == ["1", "2"] && br.stop[]
        @test read_record(root, job_id(probe(parts = 1, tag = "never"))) === nothing                           # the batch was stopped before the next job


    end
end
