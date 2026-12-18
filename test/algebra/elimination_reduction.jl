# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the elimination of a whole complex as a reduction C => C_red.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, simplicial_chain_complex, elimination_reduction, reduction_failures, homology_group, dmatrix,
    generator_count, check_dd, f_vector, apply, term_combination, Combination
include("helpers.jl")

subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in subsets(v - 1, k - 1)]
simplex_boundary(d) = [collect(s) for s in subsets(d + 2, d + 1)]
torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]

# the properties of the elimination reduction of one complex
function check_elimination(C, N)
    ρ = elimination_reduction(C, N)
    S = ρ.bottom_complex
    @test ρ.top_complex === C
    @test isempty(reduction_failures(ρ, 0:N))
    @test check_dd(S, N)
    @test all(m -> all(v -> abs(v) != 1, nonzeros(dmatrix(S, m))), 1:N)          # no unit pivot is left
    @test all(n -> homology_group(S, n) == homology_group(C, n), 0:N)
    kept = ρ.origin[2]
    @test [length(k) for k in kept] == [generator_count(S, n) for n in 0:N]
    @test all(issorted, kept)
    return ρ
end

@testset "elimination as a reduction" begin
    @testset "random complexes with known homology" begin
        rng = Xoshiro(11)
        for t in 1:60
            top = rand(rng, 1:4)
            xs = [rand(rng, 0:3) for _ in 0:top]; ys = [rand(rng, 0:3) for _ in 0:top]
            xs[end] = 0; ys[1] = 0
            diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, expected = random_complex_data(rng, xs, ys, diags; nops = 12)
            C = complex_from_matrices(dims, mats; name = "rand$t")
            ρ = check_elimination(C, top)
            @test [homology_group(ρ.bottom_complex, n) for n in 0:top] == expected
        end
    end
    @testset "simplicial complexes" begin
        for (name, facets) in [("S2", simplex_boundary(2)), ("S3", simplex_boundary(3)), ("torus7", torus7), ("rp2", rp2),
                               ("wedge", [[1, 2], [2, 3], [3, 1], [1, 4], [4, 5], [5, 1]]), ("simplex", [[1, 2, 3, 4]]), ("points", [[1], [2], [3]])]
            C = simplicial_chain_complex(facets; name = name)
            N = length(f_vector(C)) - 1
            check_elimination(C, N)
        end
        # the torus reduces to a minimal complex of rank 1, 2, 1; RP^2 keeps the 2 of its torsion
        ρ = elimination_reduction(simplicial_chain_complex(torus7), 2)
        @test [generator_count(ρ.bottom_complex, n) for n in 0:2] == [1, 2, 1]
        ρ = elimination_reduction(simplicial_chain_complex(rp2), 2)
        @test [generator_count(ρ.bottom_complex, n) for n in 0:2] == [1, 1, 1] && Matrix(dmatrix(ρ.bottom_complex, 2)) == reshape([2], 1, 1)
    end
    @testset "edge cases" begin
        C = complex_from_matrices([2], Matrix{Int}[])
        ρ = elimination_reduction(C, 0)
        @test generator_count(ρ.bottom_complex, 0) == 2 && isempty(reduction_failures(ρ, 0:0))
        D = complex_from_matrices([2, 1], [reshape([1, 0], 2, 1)])
        @test_throws ArgumentError elimination_reduction(D, 0)           # generators above N
        @test generator_count(elimination_reduction(D, 1).bottom_complex, 0) == 1
        @test_throws ArgumentError elimination_reduction(D, -1)
    end
end
