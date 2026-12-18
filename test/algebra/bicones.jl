# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: bicones and composition of equivalences.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, elimination_reduction, minimal_reduction, build_equivalence, equivalence_of, reduction_failures, equivalence_failures,
    dmatrix, generator_count, check_dd, bicone, compose, homology_group, DegreeTruncationError, graded_module, chain_complex, interner
include("helpers.jl")

function random_complex(rng, top)
    xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
    diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
    dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
    return complex_from_matrices(dims, mats)
end

@testset "bicones" begin
    @testset "graded modules with generators below degree 0" begin
        M = graded_module(Int; basis = n -> (n in -1:1 ? [10n + 1] : Int[]), mindeg = -1, name = "m")
        @test generator_count(M, -1) == 1 && generator_count(M, -2) == 0 && Teocalli.basis(M, -1) == [-9]
        C = chain_complex(M, (n, g) -> n == 0 ? [(-9, 1)] : Tuple{Int,Int}[])
        @test Teocalli.differential_of_generator(C, 0, 1) == Teocalli.term_combination(-1, 1) && iszero(Teocalli.differential_of_generator(C, -1, 1))
        @test generator_count(graded_module(Int; basis = n -> [1]), -1) == 0                  # default mindeg 0
    end

    @testset "random reductions onto a complex" begin
        rng = Xoshiro(53)
        for t in 1:15
            top = rand(rng, 1:3)
            C = random_complex(rng, top)
            ρ = random_reduction_onto(rng, C, top)
            @test check_dd(ρ.top_complex, top)
            @test isempty(reduction_failures(ρ, 0:top))
        end
    end

    @testset "the bicone of two reductions" begin
        rng = Xoshiro(59)
        for t in 1:20
            top = rand(rng, 1:3)
            C = random_complex(rng, top)
            ρ1 = random_reduction_onto(rng, C, top); ρ2 = random_reduction_onto(rng, C, top)
            bic = bicone(ρ1, ρ2)
            @test bic.graded_module.mindeg == -1
            @test [generator_count(bic, n) for n in -1:top] == [generator_count(C, 0); [generator_count(ρ1.top_complex, n) + generator_count(C, n + 1) + generator_count(ρ2.top_complex, n) for n in 0:top - 1]; generator_count(ρ1.top_complex, top) + generator_count(ρ2.top_complex, top)]
            @test check_dd(bic, top - 1) && iszero(dmatrix(bic, 0) * dmatrix(bic, 1))
            @test size(dmatrix(bic, 0)) == (generator_count(C, 0), generator_count(bic, 0))
        end
        C = random_complex(rng, 1)
        @test_throws ArgumentError bicone(random_reduction_onto(rng, C, 1), random_reduction_onto(rng, random_complex(rng, 1), 1))
    end

    @testset "composition of equivalences" begin
        rng = Xoshiro(61)
        for t in 1:15
            top = rand(rng, 1:3)
            T = random_complex(rng, top)
            ρL = elimination_reduction(T, top)
            h1 = build_equivalence(ρL, minimal_reduction(T, top))                      # A <= T => M
            M = h1.right_complex
            ρD = random_reduction_onto(rng, M, top)
            h2 = build_equivalence(ρD, minimal_reduction(ρD.top_complex, top))                 # M <= D => E
            @test isempty(equivalence_failures(h1, 0:top)) && isempty(equivalence_failures(h2, 0:top))
            E = compose(h1, h2)
            @test E.left_complex === h1.left_complex && E.right_complex === h2.right_complex
            @test isempty(equivalence_failures(E, -1:top))
            @test all(n -> homology_group(E.left_complex, n) == homology_group(E.right_complex, n), 0:top)
        end
        @test_throws ArgumentError compose(equivalence_of(minimal_reduction(random_complex(rng, 1), 1)), equivalence_of(minimal_reduction(random_complex(rng, 1), 1)))
    end
end
