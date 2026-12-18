# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: killing an epimorphism d_{first+1} onto C_first by a reduction (kill_epi), and in a range of degrees (kill_epis).
using Test
using Random
using Teocalli
using Teocalli: complex_from_matrices, kill_epi_reduction, kill_epi, kill_epis, trivial_equivalence, reduction_failures, equivalence_failures, dmatrix,
    generator_count, check_dd, homology_group
include("helpers.jl")

# a random complex whose d_{first+1} is onto C_first: C_first = Y_first only, d_{first+1} = diag(1, ..., 1) from X_{first+1}
function onto_complex(rng, top, first)
    xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
    xs[first + 1] = 0
    ys[first + 1] = rand(rng, 0:2)
    xs[first + 2] = max(xs[first + 2], ys[first + 1] + rand(rng, 0:1))
    diags = [Int[rand(rng, [1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
    diags[first + 1] = ones(Int, ys[first + 1])
    dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
    return complex_from_matrices(dims, mats)
end

@testset "kill_epi" begin
    @testset "one epimorphism" begin
        rng = Xoshiro(67)
        for t in 1:25
            top = rand(rng, 2:4); first = rand(rng, 0:top - 1)
            C = onto_complex(rng, top, first)
            ρ = kill_epi_reduction(C, first, top)
            @test isempty(reduction_failures(ρ, 0:top))
            @test check_dd(ρ.bottom_complex, top)
            @test generator_count(ρ.bottom_complex, first) == 0 && generator_count(ρ.bottom_complex, first + 1) == generator_count(C, first + 1) - generator_count(C, first)
            @test all(n -> n in (first, first + 1) || generator_count(ρ.bottom_complex, n) == generator_count(C, n), 0:top)
            @test all(n -> homology_group(ρ.bottom_complex, n) == homology_group(C, n), 0:top)
            E = kill_epi(trivial_equivalence(C), first, top)
            @test E.left_complex === C && isempty(equivalence_failures(E, 0:top))
        end
    end

    @testset "not onto" begin
        C = complex_from_matrices([1, 1], [reshape([2], 1, 1)])
        @test_throws ArgumentError kill_epi_reduction(C, 0, 1)                     # Smith form [2], not [1]
        D = complex_from_matrices([2, 1], [reshape([1, 0], 2, 1)])
        @test_throws ArgumentError kill_epi_reduction(D, 0, 1)                     # rank 1 < 2
        @test_throws ArgumentError kill_epi_reduction(D, 1, 1)                     # first + 1 above N
        @test_throws ArgumentError kill_epi_reduction(D, -1, 1)
        @test generator_count(kill_epi_reduction(complex_from_matrices([0, 2], [zeros(Int, 0, 2)]), 0, 1).bottom_complex, 1) == 2     # C_first = 0: nothing to kill
    end

    @testset "kill_epis on contractible complexes" begin
        rng = Xoshiro(71)
        for t in 1:15
            top = rand(rng, 2:4)
            C0 = complex_from_matrices(zeros(Int, top + 1), [zeros(Int, 0, 0) for _ in 1:top]; name = "zero")
            T = random_reduction_onto(rng, C0, top; maxpairs = 3).top_complex                    # pairs only: contractible
            E = trivial_equivalence(T)
            E2 = kill_epis(E, 0, top, top)                                             # kills degrees 0 .. top - 1
            @test E2.left_complex === T
            @test isempty(equivalence_failures(E2, 0:top))
            @test all(n -> generator_count(E2.right_complex, n) == 0, 0:top)
            @test check_dd(E2.right_complex, top)
        end
    end
end
