# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the execution configuration: defaults, the Slurm allocation (simulated), overrides, precedence, the session default, the one-line scheduler hint.
using Test
using Teocalli
using Teocalli: ExecutionConfig, GiB, MiB, to_dict, set_default_execution!, reset_default_execution!, default_execution, with_execution, resource_budget, scheduler_hint,
    homotopy_groups, homotopy_group, sphere, ResourceBudget, parallel_workers, with_fields, slurm_allocation
import Dates, JSON3

@testset "execution config" begin
    # the default: a conservative share of the physical memory, no time limit, the threads of the session
    c = ExecutionConfig()
    @test c.source === :default && c.memory <= Sys.total_memory() && c.memory > 0
    @test c.memory == round(Int, 0.4 * Sys.total_memory()) || c.memory < round(Int, 0.4 * Sys.total_memory())      # a cgroup limit may be lower
    @test c.workers == Threads.nthreads() && c.seconds == Inf && c.deadline === nothing && c.memo_shedding === :early && c.gc_hint === nothing
    @test c == ExecutionConfig() && hash(c) == hash(ExecutionConfig())

    # a simulated Slurm job
    env = Dict("SLURM_JOB_ID" => "123", "SLURM_CPUS_PER_TASK" => "4", "SLURM_MEM_PER_NODE" => "64000", "SLURM_JOB_END_TIME" => "1800000000")
    k = ExecutionConfig(:cluster; env, cgroup = nothing)
    @test k.source === :cluster
    @test k.memory == round(Int, 0.85 * 64000 * MiB) && k.gc_hint == k.memory
    @test k.workers == min(4, Threads.nthreads())
    @test k.deadline == Dates.unix2datetime(1800000000 - 120) && k.memo_shedding === :near_limit
    @test ExecutionConfig(:cluster; env, cgroup = nothing, deadline_margin = 600).deadline == Dates.unix2datetime(1800000000 - 600)
    # memory per CPU, no end time, no memory at all (the cgroup, then the physical memory)
    e2 = Dict("SLURM_CPUS_PER_TASK" => "8", "SLURM_MEM_PER_CPU" => "4000")
    k2 = ExecutionConfig(:cluster; env = e2, cgroup = nothing)
    @test k2.memory == round(Int, 0.85 * 8 * 4000 * MiB) && k2.deadline === nothing && any(n -> occursin("end time", n), k2.notes)
    k3 = ExecutionConfig(:cluster; env = Dict{String,String}(), cgroup = 8 * GiB)
    @test k3.memory == round(Int, 0.85 * 8 * GiB) && any(n -> occursin("cgroup", n), k3.notes) && k3.workers == Threads.nthreads()
    @test ExecutionConfig(:cluster; env = Dict{String,String}(), cgroup = nothing).memory == round(Int, 0.85 * Sys.total_memory())
    @test slurm_allocation(Dict("SLURM_CPUS_ON_NODE" => "32(x2)")).cpus == 32
    # the real environment is read too
    k4 = withenv("SLURM_CPUS_PER_TASK" => "2", "SLURM_MEM_PER_NODE" => "1000", "SLURM_JOB_END_TIME" => nothing) do
        ExecutionConfig(:cluster; cgroup = nothing)
    end
    @test k4.memory == round(Int, 0.85 * 1000 * MiB) && k4.workers == min(2, Threads.nthreads())
    # the default config ignores the scheduler: same value with or without the variables
    d2 = withenv("SLURM_JOB_ID" => "1", "SLURM_CPUS_PER_TASK" => "2", "SLURM_MEM_PER_NODE" => "1000") do
        ExecutionConfig()
    end
    @test d2 == ExecutionConfig()

    # overrides
    o = ExecutionConfig(:cluster; env, cgroup = nothing, memory = 200GiB, workers = 1, seconds = 60.0, memo_shedding = :off)
    @test o.memory == 200GiB && o.workers == 1 && o.seconds == 60.0 && o.memo_shedding === :off && o.deadline == k.deadline
    @test ExecutionConfig(; memory = 3GiB).memory == 3GiB
    @test with_fields(c; memory = 1GiB, workers = 1).memory == 1GiB && with_fields(c; workers = 1).memory == c.memory
    @test_throws ArgumentError ExecutionConfig(; memroy = 1)
    @test_throws ArgumentError ExecutionConfig(; memo_shedding = :sometimes)
    @test_throws ArgumentError ExecutionConfig(; workers = 0)
    @test_throws ArgumentError ExecutionConfig(:grid)
    @test_throws ArgumentError ExecutionConfig(; memory_fraction = 1.5)

    # the canonical dictionary: plain values, the same bytes for the same configuration, JSON-able, no infinity
    @test JSON3.write(to_dict(k)) == JSON3.write(to_dict(ExecutionConfig(:cluster; env, cgroup = nothing)))
    @test to_dict(c)["seconds"] === nothing && to_dict(k)["deadline"] == string(k.deadline, "Z") && to_dict(k)["memory_bytes"] == k.memory
    @test JSON3.read(JSON3.write(to_dict(o)))["memory_bytes"] == 200GiB
    @test occursin("ExecutionConfig(:default", sprint(show, c)) && occursin("GiB", sprint(show, MIME"text/plain"(), k)) && occursin("note", sprint(show, MIME"text/plain"(), k3))

    # the budget of a config
    b = resource_budget(c)
    @test b.bytes == c.memory && b.rss == c.memory && b.rss_fraction == 0.85 && b.soft == c.memory ÷ 2 && b.seconds == Inf && b.deadline === nothing
    @test resource_budget(with_fields(c; memo_shedding = :off)).soft == c.memory
    @test resource_budget(k).soft == round(Int, 0.85 * k.memory) && resource_budget(k).deadline == k.deadline

    # the one line for a scheduler under the default config: once, only for :default, only with a scheduler, and nothing else changes
    Teocalli.SCHEDULER_HINT_SHOWN[] = false
    io = IOBuffer()
    @test !scheduler_hint(c; io, env = Dict{String,String}()) && isempty(take!(io))
    @test !scheduler_hint(k; io, env) && isempty(take!(io))
    @test scheduler_hint(c; io, env)
    msg = String(take!(io))
    @test count('\n', msg) == 1 && occursin("ExecutionConfig(:cluster)", msg) && occursin("SLURM_JOB_ID", msg)
    @test !scheduler_hint(c; io, env) && isempty(take!(io))
    Teocalli.SCHEDULER_HINT_SHOWN[] = false

    # workers: the active configuration sets the number of tasks of a parallel region, never above the threads
    @test parallel_workers() == Threads.nthreads()
    with_execution(with_fields(c; workers = 1)) do
        @test parallel_workers() == 1
        @test default_execution().workers == 1
    end
    with_execution(with_fields(c; workers = 1000)) do
        @test parallel_workers() == Threads.nthreads()
    end
    Teocalli.PARALLEL_WORKERS[] = 1
    with_execution(with_fields(c; workers = 1000)) do
        @test parallel_workers() == 1                                    # the tests' own setting wins
    end
    Teocalli.PARALLEL_WORKERS[] = 0

    # precedence: an explicit budget, then exec, then the session default
    small = with_fields(c; memory = 3GiB, seconds = 600.0, workers = 1)
    r = homotopy_groups(sphere(2), 3; exec = small)
    @test r.exec == small && r.budget.bytes == 3GiB && r.budget.seconds == 600.0 && r.budget.rss == 3GiB && [string(homotopy_group(r, k)) for k in 2:3] == ["Z", "Z"]
    bud = ResourceBudget(seconds = 500.0, bytes = 2GiB)
    r = homotopy_groups(sphere(2), 3; exec = small, budget = bud)
    @test r.exec === nothing && r.budget == bud
    set_default_execution!(small)
    try
        @test default_execution() == small
        r = homotopy_groups(sphere(2), 3)
        @test r.exec == small && r.budget.bytes == 3GiB
        @test homotopy_groups(sphere(2), 3; exec = c).exec == c
    finally
        reset_default_execution!()
    end
    @test default_execution() == ExecutionConfig()

    # the values do not depend on the configuration
    base = homotopy_groups(sphere(3), 5)
    for cfg in (with_fields(c; workers = 1), with_fields(c; memo_shedding = :off), with_fields(c; memory = 2GiB, memo_shedding = :near_limit))
        r = homotopy_groups(sphere(3), 5; exec = cfg)
        @test [homotopy_group(r, k) for k in 2:5] == [homotopy_group(base, k) for k in 2:5]
    end
end

@testset "execution config as a dictionary, store mode, process_rss" begin
    using Teocalli: process_rss, current_rss, store_put!, store_get, cache_dir
    for c in (ExecutionConfig(), ExecutionConfig(:cluster; env = Dict("SLURM_JOB_ID" => "1", "SLURM_CPUS_PER_TASK" => "2", "SLURM_MEM_PER_NODE" => "8000", "SLURM_JOB_END_TIME" => "1800000000"), cgroup = nothing),
              ExecutionConfig(; memory = 3GiB, seconds = 120.0, store_mode = :readonly, store = "/tmp/x"), ExecutionConfig(; deadline = 1.8e9))
        d = to_dict(c)
        @test ExecutionConfig(d) == c                                                                       # through plain values
        @test ExecutionConfig(JSON3.read(JSON3.write(d))) == c                                              # through JSON
        @test ExecutionConfig(Dict(Symbol(k) => v for (k, v) in d)) == c
    end
    @test_throws ArgumentError ExecutionConfig(merge(to_dict(ExecutionConfig()), Dict("bogus" => 1)))
    @test_throws ArgumentError ExecutionConfig(Dict("source" => "default"))
    @test_throws ArgumentError ExecutionConfig(; store_mode = :append)
    @test to_dict(ExecutionConfig(; store_mode = :readonly))["store_mode"] == "readonly"
    # a read-only store refuses writes and still reads
    mktempdir() do dir
        @test store_put!("k", UInt8[1, 2, 3]; dir, mode = :readwrite)
        ro = ExecutionConfig(; store_mode = :readonly)
        @test_throws ArgumentError with_execution(() -> store_put!("k2", UInt8[1]; dir), ro)
        @test with_execution(() -> store_get("k"; dir), ro) == UInt8[1, 2, 3] && store_get("k2"; dir) === nothing
    end
    # the resident size of another process
    @test process_rss(getpid()) > 0 && abs(process_rss(getpid()) - current_rss()) < 0.5 * current_rss()
    p = open(`sleep 5`)
    @test process_rss(getpid(p)) > 0
    kill(p); wait(p)
    @test process_rss(99999999) == 0
end
