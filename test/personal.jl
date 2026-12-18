# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the defaults for a person at a terminal: progress lines, the threads hint, readable partial results, errors that say what to do, the bounded local store.
using Test
using Teocalli
using Teocalli: homotopy_groups, homotopy_group, sphere, delta, ResourceBudget, ExecutionConfig, with_fields, MiB, GiB, AbelianGroup, Progress, progress_line!, PROGRESS_DELAY, THREAD_HINT_DELAY,
    THREAD_HINT_SHOWN, cache_dir, cache_size, clear_cache, store_put!, store_get

@testset "progress" begin
    old = PROGRESS_DELAY[]
    try
        PROGRESS_DELAY[] = 0.0
        io = IOBuffer()
        r = homotopy_groups(sphere(2), 4; progress_io = io)
        out = String(take!(io))
        lines = split(strip(out), '\n')
        @test length(lines) == 3 && all(startswith(l, "Teocalli: ") for l in lines)
        @test occursin("computing pi_2", lines[1]) && occursin("computing pi_4", lines[3]) && occursin("killing pi_3 = Z", lines[3])
        @test all(l -> occursin(r"\[[0-9.]+ s; [0-9.]+ GiB (resident|footprint|private), [0-9.]+ GiB heap\]$", l), lines)
        # verbose = false is silent, and so is a run shorter than the delay
        io = IOBuffer(); homotopy_groups(sphere(2), 3; progress_io = io, verbose = false); @test isempty(take!(io))
        PROGRESS_DELAY[] = 1e6
        io = IOBuffer(); homotopy_groups(sphere(2), 3; progress_io = io); @test isempty(take!(io))
        # a stop is reported on its own line
        PROGRESS_DELAY[] = 0.0
        io = IOBuffer(); homotopy_groups(sphere(3), 4; progress_io = io, budget = ResourceBudget(seconds = 0.0)); @test occursin("over budget (time)", String(take!(io)))
    finally
        PROGRESS_DELAY[] = old
    end

    # the hint about threads: only with one thread, only after the delay, once
    THREAD_HINT_SHOWN[] = false
    oldh = THREAD_HINT_DELAY[]
    try
        THREAD_HINT_DELAY[] = 0.0
        io = IOBuffer(); p = Progress(io, true, time_ns())
        progress_line!(p, "x"; force = true, threads = 4); @test !occursin("julia -t auto", String(take!(io)))
        progress_line!(p, "x"; force = true, threads = 1); @test occursin("julia -t auto", String(take!(io)))
        progress_line!(p, "x"; force = true, threads = 1); @test !occursin("julia -t auto", String(take!(io)))
        THREAD_HINT_SHOWN[] = false; THREAD_HINT_DELAY[] = 1e6
        progress_line!(p, "x"; force = true, threads = 1); @test !occursin("julia -t auto", String(take!(io)))
    finally
        THREAD_HINT_DELAY[] = oldh; THREAD_HINT_SHOWN[] = false
    end
end

@testset "readable results" begin
    G = AbelianGroup(1, [2])
    @test sprint(show, MIME"text/plain"(), G) == "Z ⊕ Z/2" && string(G) == "Z + Z/2" && sprint(show, MIME"text/plain"(), AbelianGroup(0, Int[])) == "0"
    @test sprint(show, MIME"text/plain"(), AbelianGroup(2, [2, 4])) == "Z^2 ⊕ Z/2 ⊕ Z/4"
    r = homotopy_groups(sphere(2), 4; verbose = false)
    txt = sprint(show, MIME"text/plain"(), r)
    @test occursin("pi_2 = Z", txt) && occursin("pi_4 = Z/2", txt) && !occursin("Stopped", txt) && occursin("Homotopy groups of", txt)
    @test occursin("computed", sprint(show, r)) && sprint(show, r.degrees[1]) == "pi_2 = Z"
    # a partial result says which degree stopped, why and what to do
    r = homotopy_groups(sphere(3), 5; verbose = false, budget = ResourceBudget(seconds = 0.0))
    txt = sprint(show, MIME"text/plain"(), r)
    @test occursin("Stopped at pi_2", txt) && occursin("ran out of time", txt) && occursin("ExecutionConfig(seconds", txt)
    r = homotopy_groups(sphere(3), 5; verbose = false, exec = with_fields(ExecutionConfig(); memory = 1 * MiB))
    txt = sprint(show, MIME"text/plain"(), r)
    @test r.degrees[1].status === :over_budget && r.degrees[1].limit === :memory
    @test occursin("ran out of memory", txt) && occursin("ExecutionConfig(memory = ", txt) && occursin("resident", txt)
end

@testset "errors that say what to do" begin
    circle = [[1, 2], [2, 3], [1, 3]]
    r = homotopy_groups(circle, 3; verbose = false)
    d = r.degrees[1]
    @test d.status === :not_computed && occursin("not simply connected", d.reason) && occursin("abelianization is Z", d.reason) && occursin("universal cover", d.reason)
    # a simplicial set that is not simply connected, or not reduced, or a degree that makes no sense
    e = try; homotopy_groups(sphere(1), 3; verbose = false); nothing; catch ex; ex; end
    @test e isa ArgumentError && occursin("H_1", e.msg) && occursin("not simply connected", e.msg) && occursin("universal cover", e.msg) && occursin("pi_1 gate", e.msg)
    e = try; homotopy_groups(delta(1), 3; verbose = false); nothing; catch ex; ex; end
    @test e isa ArgumentError && occursin("not reduced", e.msg) && occursin("input_model", e.msg)
    e = try; homotopy_groups(sphere(2), 1; verbose = false); nothing; catch ex; ex; end
    @test e isa ArgumentError && occursin("pi_n is computed for n = 2", e.msg)
end

@testset "the local store" begin
    mktempdir() do dir
        cfg = with_fields(ExecutionConfig(); store = dir)
        @test cache_dir(cfg) == dir && isfile(joinpath(dir, ".teocalli-store"))
        @test cache_size(dir) == 0 && store_get("a"; dir) === nothing
        @test store_put!("a", fill(0x01, 100); dir, limit = 250) && store_get("a"; dir) == fill(0x01, 100)
        sleep(0.05); @test store_put!("b", fill(0x02, 100); dir, limit = 250)
        @test cache_size(dir) == 200
        sleep(0.05); @test store_get("a"; dir) !== nothing                              # a hit makes `a` the most recently used
        sleep(0.05); @test store_put!("c", fill(0x03, 100); dir, limit = 250)           # over the cap: `b`, the least recently used, goes
        @test store_get("b"; dir) === nothing && store_get("a"; dir) !== nothing && store_get("c"; dir) !== nothing && cache_size(dir) == 200
        @test !store_put!("big", zeros(UInt8, 300); dir, limit = 250) && store_get("big"; dir) === nothing         # larger than the cap: refused
        @test store_put!("a", fill(0x09, 50); dir, limit = 250) && store_get("a"; dir) == fill(0x09, 50)           # the same key is replaced
        @test clear_cache(dir) == cache_size(dir) + 150 && cache_size(dir) == 0 && isfile(joinpath(dir, ".teocalli-store"))
    end
    mktempdir() do dir
        write(joinpath(dir, "mine.txt"), "x")
        e = try; clear_cache(dir); nothing; catch ex; ex; end
        @test e isa ArgumentError && occursin("not a Teocalli store", e.msg) && isfile(joinpath(dir, "mine.txt"))        # a directory that is not a store is never emptied
    end
    d = cache_dir(); @test isdir(d) && occursin("scratchspaces", d) && cache_size(d) >= 0
end
