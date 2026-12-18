# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the Smith isomorphism and the minimal reduction C => M.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, simplicial_chain_complex, smith_reduction, minimal_reduction, is_minimal_complex,
    minimal_homology, reduction_failures, homology_group, dmatrix, generator_count, check_dd, f_vector
include("helpers.jl")

subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in subsets(v - 1, k - 1)]
simplex_boundary(d) = [collect(s) for s in subsets(d + 2, d + 1)]
torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]

function check_minimal(C, N)
    ρ = minimal_reduction(C, N)
    M = ρ.bottom_complex
    @test ρ.top_complex === C
    @test isempty(reduction_failures(ρ, 0:N))
    @test check_dd(M, N) && is_minimal_complex(M, N)
    @test all(n -> minimal_homology(M, n) == homology_group(C, n), 0:N)
    return ρ
end

@testset "minimal complex" begin
    @testset "Smith isomorphism" begin
        rng = Xoshiro(5)
        for t in 1:30
            top = rand(rng, 1:4)
            xs = [rand(rng, 0:3) for _ in 0:top]; ys = [rand(rng, 0:3) for _ in 0:top]
            xs[end] = 0; ys[1] = 0
            diags = [Int[rand(rng, [1, 2, 2, 3, 6]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 12)
            C = complex_from_matrices(dims, mats)
            ρ = smith_reduction(C, top)
            @test isempty(reduction_failures(ρ, 0:top))
            @test Teocalli.is_zero_morphism(ρ.h)
            @test all(n -> generator_count(ρ.bottom_complex, n) == generator_count(C, n), 0:top)
            @test check_dd(ρ.bottom_complex, top)
        end
    end
    @testset "random complexes with known homology" begin
        rng = Xoshiro(17)
        for t in 1:60
            top = rand(rng, 1:4)
            xs = [rand(rng, 0:3) for _ in 0:top]; ys = [rand(rng, 0:3) for _ in 0:top]
            xs[end] = 0; ys[1] = 0
            diags = [Int[rand(rng, [1, 1, 2, 2, 3, 4]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            diags = [sort(d) for d in diags]
            dims, mats, expected = random_complex_data(rng, xs, ys, diags; nops = 12)
            C = complex_from_matrices(dims, mats)
            ρ = check_minimal(C, top)
            @test [minimal_homology(ρ.bottom_complex, n) for n in 0:top] == expected
        end
    end
    @testset "simplicial complexes" begin
        for (name, facets) in [("S2", simplex_boundary(2)), ("S3", simplex_boundary(3)), ("torus7", torus7), ("rp2", rp2),
                               ("wedge", [[1, 2], [2, 3], [3, 1], [1, 4], [4, 5], [5, 1]]), ("simplex", [[1, 2, 3, 4]])]
            C = simplicial_chain_complex(facets; name = name)
            check_minimal(C, length(f_vector(C)) - 1)
        end
        ρ = minimal_reduction(simplicial_chain_complex(rp2), 2)
        @test [generator_count(ρ.bottom_complex, n) for n in 0:2] == [1, 1, 1] && Matrix(dmatrix(ρ.bottom_complex, 2)) == reshape([2], 1, 1)
        @test minimal_homology(ρ.bottom_complex, 1) == AbelianGroup(0, [2]) && minimal_homology(ρ.bottom_complex, 2) == AbelianGroup(0, Int[])
        # Z/4 + Z/6 ~ Z/2 + Z/12 is a divisibility chain: a complex with d = diag(2, 12)
        C = complex_from_matrices([2, 2], [[2 0; 0 12]])
        ρ = minimal_reduction(C, 1)
        @test minimal_homology(ρ.bottom_complex, 0) == AbelianGroup(0, [2, 12]) == homology_group(C, 0)
        # a non-minimal complex is recognised
        @test !is_minimal_complex(complex_from_matrices([2, 2], [[1 0; 0 3]]), 1)
        @test is_minimal_complex(complex_from_matrices([2, 2], [[2 0; 0 3]]), 1)
        @test !is_minimal_complex(complex_from_matrices([2, 2], [[2 3; 0 0]]), 1)       # two entries in one row
    end
end
