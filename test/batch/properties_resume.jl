# SPDX-License-Identifier: GPL-3.0-or-later
# Property test of the batch runner, continued: a job cancelled in the middle (the controller's cancel file, after its first degree) keeps the degrees it streamed, and the
# rerun on the same root gives the bytes of a direct call. The direct call runs in a task of its own meanwhile (it is the slow part at -O0).
using Test
using Teocalli
using Teocalli: canonical_json, to_dict, homotopy_groups, ExecutionConfig, GiB
using Teocalli.Batch: facet_job, job_id, read_record, LocalBackend, MemoryClass, run_batch, load_input, read_partial, FacetInput
isdefined(Main, :GENERATORS_LOADED) || include(joinpath(@__DIR__, "..", "generators.jl"))

@testset "batch properties: a cancelled job, rerun, equals a direct call" begin
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    mktempdir() do dir
        p = joinpath(dir, "S3.txt"); write(p, join((join(f, ",") for f in NAMED_SC[1]), "\n") * "\n")
        job = facet_job(p; n = 5)
        input = job.input::FacetInput
        want = Threads.@spawn canonical_json(to_dict(homotopy_groups(load_input(input), 5; model = :contractible, name = input.name, facets_sha256 = input.sha256, verbose = false)))
        root = joinpath(dir, "resume")
        be = LocalBackend(; workers = 1, restart_rss = 0.9)
        cancel = joinpath(root, "control", "cancel.local-$(getpid())")
        stopper = @async begin
            t0 = time()
            while time() - t0 < 180 && length(read_partial(root, job_id(job))) < 2; sleep(0.05); end
            touch(cancel)
        end
        s1 = run_batch([job]; backend = be, classes = [cls], root)
        wait(stopper)
        r1 = read_record(root, job_id(job))
        @test r1 !== nothing && s1.outcomes[job_id(job)] == "interrupted" && length(r1["streamed"]) >= 1 && length(r1["streamed"]) < 4
        isfile(cancel) && rm(cancel)
        s2 = run_batch([job]; backend = be, classes = [cls], root)
        r2 = read_record(root, job_id(job))
        @test s2.outcomes[job_id(job)] == "complete" && isempty(r2["conflicts"]) && canonical_json(r2["result"]) == fetch(want)
    end
end
