# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch cold workers: a fresh worker process for each job gives the bytes of a direct call (and so the same as the warm workers of local.jl and slurm.jl).
using Test
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, sphere, ExecutionConfig, GiB
using Teocalli.Batch: constructor_job, job_id, read_record, LocalBackend, MemoryClass

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

@testset "batch cold workers" begin
    begin

        # a real invariant in cold workers (a fresh process for each job): the bytes of a direct call
        jobs2 = [constructor_job(:sphere, 3; n = 4), constructor_job(:sphere, 2; n = 3)]
        rc = mktempdir()
        sc = Batch.run_batch(jobs2; backend = LocalBackend(; workers = 1, max_jobs = 1, restart_rss = 0.9, preload = PRELOAD), classes = [MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))], root = rc)
        @test all(==("complete"), values(sc.outcomes))
        @test canonical_json(read_record(rc, job_id(jobs2[1]))["result"]) == canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false)))
        @test canonical_json(read_record(rc, job_id(jobs2[2]))["result"]) == canonical_json(to_dict(homotopy_groups(sphere(2), 3; verbose = false)))
        @test length(Set(read_record(rc, id)["attempts"][1]["worker_pid"] for id in sc.ids)) == 2
    end
end
