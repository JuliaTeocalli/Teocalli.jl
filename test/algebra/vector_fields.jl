# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: discrete vector fields and the reduction onto the critical cells.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, elimination_reduction, reduction_failures, homology_group, generator_count, m_vf, acyclic_pairs, vector_field,
    vector_field_reduction, simplicial_chain_complex, simplicial_set_chain_complex, input_model, f_vector, check_dd
include("helpers.jl")

@testset "discrete vector fields" begin
    @testset "m_vf" begin
        # column 1 = rows {1, 2}, column 2 = rows {1, 3}: the first pair is (1, 1); row 1 is then a source, so column 2 pairs row 3
        @test m_vf([[(1, 1), (2, 1)], [(1, 1), (3, 1)]], 3) == [(1, 1), (3, 2)]
        # a value 2 is never a row of a pair
        @test m_vf([[(1, 2), (2, 1)]], 2) == [(2, 1)] && isempty(m_vf([[(1, 2)]], 1))
        # a minimal row (face of a paired column) is refused when another row of its column is a source
        @test m_vf([[(1, 1), (2, 1)], [(1, 1), (2, 1)]], 2) == [(1, 1)]
        @test isempty(m_vf([Tuple{Int,Int}[]], 3))
    end

    @testset "admissibility" begin
        # two pairs that are each other's face: a closed V-path
        D = sparse([1 1; 1 1])
        kept, dropped = acyclic_pairs(D, [(1, 1), (2, 2)])
        @test isempty(kept) && length(dropped) == 2
        # a one-way dependence is fine
        kept, dropped = acyclic_pairs(sparse([1 1; 0 1]), [(1, 1), (2, 2)])
        @test kept == [(1, 1), (2, 2)] && isempty(dropped)
        # a 3-cycle among pairs plus an innocent bystander
        D3 = sparse([1 1 0 0; 0 1 1 0; 1 0 1 0; 0 0 0 1])
        kept, dropped = acyclic_pairs(D3, [(1, 1), (2, 2), (3, 3), (4, 4)])
        @test kept == [(4, 4)] && length(dropped) == 3
        # a planted closed V-path is caught when its pivots are eliminated: the second pivot is no longer a unit
        C = complex_from_matrices([2, 2], [[1 1; 1 1]])
        @test_throws ArgumentError elimination_reduction(C, 1; pivots = [(1, 1, 1), (1, 2, 2)])
        ρ = elimination_reduction(C, 1; pivots = [(1, 1, 1)])
        @test isempty(reduction_failures(ρ, 0:1))
        @test_throws ArgumentError elimination_reduction(C, 1; pivots = [(3, 1, 1)])
    end

    @testset "non-unit entries are never paired" begin
        C = complex_from_matrices([1, 1], [reshape([2], 1, 1)])
        @test vector_field(C, 1)[1] == Tuple{Int,Int,Int}[]
        ρ = vector_field_reduction(C, 1)
        @test [generator_count(ρ.bottom_complex, n) for n in 0:1] == [1, 1] && isempty(reduction_failures(ρ, 0:1))
    end

    @testset "random complexes" begin
        rng = Xoshiro(73)
        for t in 1:40
            top = rand(rng, 1:4)
            xs = [rand(rng, 0:3) for _ in 0:top]; ys = [rand(rng, 0:3) for _ in 0:top]
            diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 12)
            C = complex_from_matrices(dims, mats)
            ρ = vector_field_reduction(C, top)
            @test isempty(reduction_failures(ρ, 0:top)) && check_dd(ρ.bottom_complex, top)
            @test all(n -> homology_group(ρ.bottom_complex, n) == homology_group(C, n), 0:top)
            @test all(n -> generator_count(ρ.bottom_complex, n) <= generator_count(C, n), 0:top)
            # every pair is a unit entry of the original matrix, every cell is in at most one pair
            pairs = ρ.origin[3]
            @test all(abs(Matrix(Teocalli.dmatrix(C, m))[a, b]) == 1 for (m, a, b) in pairs)
            @test length(unique(vcat([(m - 1, a) for (m, a, b) in pairs], [(m, b) for (m, a, b) in pairs]))) == 2 * length(pairs)
        end
    end

    @testset "simplicial complexes and models" begin
        sub(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in sub(v - 1, k - 1)]
        sph(d) = [collect(s) for s in sub(d + 2, d + 1)]
        torus = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(torus, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
        rp2f = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]
        for (name, K) in [("S2", sph(2)), ("S3", sph(3)), ("torus", torus), ("rp2", rp2f), ("simplex", [[1, 2, 3, 4, 5]])]
            dim = maximum(length, K) - 1
            for C in (simplicial_chain_complex(K; name = name), simplicial_set_chain_complex(input_model(K, :reduce)), simplicial_set_chain_complex(input_model(K, :contractible)))
                ρ = vector_field_reduction(C, dim)
                @test isempty(reduction_failures(ρ, 0:dim))
                @test all(n -> homology_group(ρ.bottom_complex, n) == homology_group(C, n), 0:dim)
                @test sum(generator_count(ρ.bottom_complex, n) for n in 0:dim) <= sum(generator_count(C, n) for n in 0:dim)
            end
        end
        # a simplex collapses to a point (every pair is a collapse), and the critical complex of a sphere has few cells
        ρ = vector_field_reduction(simplicial_chain_complex([[1, 2, 3, 4, 5]]), 4)
        @test sum(generator_count(ρ.bottom_complex, n) for n in 0:4) <= 3
    end
end
