# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch local backend: the pool with one and two workers gives the same bytes as a direct call, and a rerun repeats nothing.
using Test
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, sphere, moore_space, ExecutionConfig, GiB, MiB
using Teocalli.Batch: Job, ConstructorInput, job_id, constructor_job, read_record, LocalBackend, SlurmBackend, MockScheduler, MemoryClass, run_batch, partial_path, slurm_script, signal!, slurm_time_seconds

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)

@testset "batch local backend" begin
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    jobs = [constructor_job(:sphere, 3; n = 4), constructor_job(:sphere, 2; n = 3)]
    direct = Dict(job_id(jobs[1]) => canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false))),
                  job_id(jobs[2]) => canonical_json(to_dict(homotopy_groups(sphere(2), 3; verbose = false))))
    results(root, s) = Dict(id => canonical_json(read_record(root, id)["result"]) for id in s.ids)

    @testset "local: one warm worker, two workers" begin
        mktempdir() do r1; mktempdir() do r2
            s1 = run_batch(jobs; backend = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD), classes = [cls], root = r1)
            s2 = run_batch(jobs; backend = LocalBackend(; workers = 2, restart_rss = 0.9, preload = PRELOAD), classes = [cls], root = r2)
            @test all(==("complete"), values(s1.outcomes)) && all(==("complete"), values(s2.outcomes)) && !s1.stopped && !s2.stopped
            @test results(r1, s1) == results(r2, s2) == direct
            pids = Set(read_record(r2, id)["attempts"][1]["worker_pid"] for id in s2.ids)
            @test length(pids) == 2                                                                            # both workers took jobs
            @test length(Set(read_record(r1, id)["attempts"][1]["worker_pid"] for id in s1.ids)) == 1         # one warm worker ran both
            # a rerun on the same root repeats nothing
            s3 = run_batch(jobs; backend = LocalBackend(; workers = 1, preload = PRELOAD), classes = [cls], root = r1)
            @test all(id -> length(read_record(r1, id)["attempts"]) == 1, s3.ids) && all(==("complete"), values(s3.outcomes))
        end end
    end

end
