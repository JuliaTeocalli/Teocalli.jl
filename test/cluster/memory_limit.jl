# SPDX-License-Identifier: GPL-3.0-or-later
# Cluster simulation, job 1: a container with `docker run --memory=3g --memory-swap=3g`. The default ExecutionConfig reads the cgroup limit, so jobs that outgrow it must end
# `over_budget(memory)` through the library's own check, with no worker killed by the controller's cap and no OOM kill by the kernel (the workflow checks `docker inspect` for OOMKilled=false).
# Method: batch jobs under the cgroup limit; ref: cgroups v2 memory.max (kernel documentation), Teocalli.Budget.
using Test, Teocalli
using Teocalli: ExecutionConfig, GiB, canonical_json, to_dict, homotopy_groups, sphere, default_execution
using Teocalli.Batch

const PRELOAD = joinpath(@__DIR__, "probe_grow.jl")
include(PRELOAD)

@testset "memory limit of the container" begin
    limit = Teocalli.cgroup_memory_limit()
    @info "cgroup memory limit" limit
    @test limit !== nothing && limit <= 3.01 * GiB
    exec = ExecutionConfig()
    @test exec.memory <= limit                                                           # the default configuration reads the cgroup limit
    cls = MemoryClass("container", exec)
    grow = [Job(ConstructorInput(:sphere, [2]), :_grow; tag = string("g", i)) for i in 1:3]
    ok = constructor_job(:sphere, 3; n = 4)
    mktempdir() do root
        # one worker at a time: two workers growing together would add up to more than the container has
        s = run_batch([grow; ok]; backend = LocalBackend(; workers = 1, preload = PRELOAD, restart_rss = 0.9), classes = [cls], root, verbose = false)
        for j in grow
            r = read_record(root, job_id(j))
            @test r["outcome"] == "over_budget(memory)"
            @test all(a -> a["outcome"] != "killed(memory)" && a["outcome"] != "crashed", r["attempts"])        # stopped by the budget, not by a kill
        end
        r = read_record(root, job_id(ok))
        @test r["outcome"] == "complete"
        @test canonical_json(r["result"]) == canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false)))
    end
end
