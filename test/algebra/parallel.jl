# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: threads within a degree: the parallel region, the locked interners and memo tables, and the identity of the results for 1, 2, 4 and 8 workers.
using Test
using Random
using Teocalli
using Teocalli: parallel_foreach, Interner, intern!, generator, MemoTable, memo_put!, memo_get, term_combination, sphere, cartesian_product, whitehead_base, kill_degree, dmatrix, generator_count,
    homotopy_groups, homotopy_group, AbelianGroup, with_budget, ResourceBudget, OverBudget, check_budget

# a vector with indices 0:n-1 (item i is i), for the indexing of parallel_foreach
struct ZeroBased <: AbstractVector{Int}
    n::Int
end
Base.axes(v::ZeroBased) = (Base.IdentityUnitRange(0:v.n - 1),)
Base.size(v::ZeroBased) = (v.n,)
Base.getindex(v::ZeroBased, i::Int) = (checkbounds(v, i); i)

with_workers(f, k) = (old = (Teocalli.PARALLEL_WORKERS[], Teocalli.PARALLEL_MIN[]); Teocalli.PARALLEL_WORKERS[] = k; Teocalli.PARALLEL_MIN[] = 2;
                      try f() finally Teocalli.PARALLEL_WORKERS[], Teocalli.PARALLEL_MIN[] = old end)

@testset "parallel regions" begin
    @testset "parallel_foreach" begin
        for k in (1, 2, 4, 8)
            with_workers(k) do
                acc = Threads.Atomic{Int}(0)
                parallel_foreach(i -> Threads.atomic_add!(acc, i), 1:1000)
                @test acc[] == 500500
                acc0 = Threads.Atomic{Int}(0)                       # a vector whose indices start at 0: every item once, none outside
                parallel_foreach(i -> Threads.atomic_add!(acc0, i), ZeroBased(1000))
                @test acc0[] == 499500
                @test !Teocalli.PARALLEL[]
                @test_throws ErrorException parallel_foreach(i -> i == 77 ? error("boom") : nothing, 1:1000)
                @test !Teocalli.PARALLEL[]
            end
        end
        # a nested region runs serially, and an OverBudget in a worker comes out as itself
        with_workers(4) do
            @test_throws OverBudget with_budget(ResourceBudget(seconds = 0.0)) do
                parallel_foreach(i -> check_budget("test"), 1:100)
            end
        end
    end

    @testset "interners and memo tables under contention" begin
        with_workers(8) do
            I = Interner{Tuple{Int,Int}}()
            gens = [(i % 97, i) for i in 1:4000]
            ids = Vector{Int32}(undef, 4000)
            rng = MersenneTwister(7)
            for round in 1:3
                order = shuffle(rng, 1:4000)
                parallel_foreach(i -> (ids[i] = intern!(I, gens[i])), order)
            end
            @test length(I) == 4000 && length(unique(ids)) == 4000
            @test all(generator(I, ids[i]) == gens[i] for i in 1:4000)
            m = MemoTable("race")
            parallel_foreach(i -> (memo_put!(m, 3, i, term_combination(3, i % 50 + 1, 3)); memo_get(m, 3, i); memo_get(m, 3, i % 7 + 1)), 1:2000)
            @test m.entries == 2000 && all(memo_get(m, 3, i) == term_combination(3, i % 50 + 1, 3) for i in 1:2000)
        end
    end

    @testset "the matrices and groups are the same for every number of workers" begin
        function matrices(mk, steps, N)
            S = mk()
            out = Any[]
            for n in steps
                S = kill_degree(S, n)
                push!(out, [Matrix(dmatrix(S.effective_equivalence.right_complex, d)) for d in 1:N])
            end
            return out
        end
        cases = [("S^2 x S^2, kill of pi_2", () -> whitehead_base(cartesian_product(sphere(2), sphere(2)); top = 4), [2], 4),
                 ("S^3, kills of pi_3, pi_4", () -> whitehead_base(sphere(3)), [3, 4], 5),
                 ("S^2, kills of pi_2, pi_3", () -> whitehead_base(sphere(2)), [2, 3], 4)]
        for (name, mk, steps, N) in cases
            ref = with_workers(1) do
                matrices(mk, steps, N)
            end
            for k in (2, 4, 8)
                @test with_workers(() -> matrices(mk, steps, N), k) == ref
            end
        end
        r = with_workers(8) do
            homotopy_groups(sphere(3), 5)
        end
        @test [homotopy_group(r, k) for k in 2:5] == [AbelianGroup(0, Int[]), AbelianGroup(1, Int[]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
    end
end
