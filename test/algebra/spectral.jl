# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: filtered complexes and their spectral sequences, and the spectral sequence of a bicomplex.
using Test
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, filtered_complex, spectral_sequence_group, spectral_sequence_infinity, spectral_sequence_convergence, dr_map, dr_invariants, er_next_by_homology, homology_filtration_pieces, convergence_failures,
    check_filtration, homology_group, tensor_product, truncate_degree, interner, generator, simplicial_set_chain_complex, sphere, moore

const ZG = AbelianGroup(1, Int[]); const OG = AbelianGroup(0, Int[])

@time @testset "spectral sequences of filtered complexes" begin
    # a = (degree 2, filtration 3) with d a = k b, b = (degree 1, filtration 0): d^3 = multiplication by k
    for (k, fa) in [(2, 2), (3, 3), (5, 4)]
        C = complex_from_matrices([1, 1, 1, 0, 0, 0, 0], [zeros(Int, 1, 1), reshape([k], 1, 1), zeros(Int, 1, 0), zeros(Int, 0, 0), zeros(Int, 0, 0), zeros(Int, 0, 0)])
        F = filtered_complex(C, (n, i) -> n == 2 ? fa : 0)
        @test check_filtration(F, 3)
        @test spectral_sequence_group(F, 1, fa, 2 - fa) == ZG && spectral_sequence_group(F, 1, 0, 1) == ZG
        for r in 1:fa
            m = dr_map(F, r, fa, 2 - fa)
            if r == fa
                @test m.M == reshape([k], 1, 1)
                ker, img, cok = dr_invariants(m)
                @test ker == OG && img == ZG && cok == AbelianGroup(0, [k])
            else
                @test spectral_sequence_group(F, r, fa, 2 - fa) == ZG     # the differential is zero before level fa
            end
        end
        @test spectral_sequence_group(F, fa + 1, 0, 1) == AbelianGroup(0, [k]) && spectral_sequence_group(F, fa + 1, fa, 2 - fa) == OG
        @test spectral_sequence_infinity(F, 0, 1) == AbelianGroup(0, [k])
        @test spectral_sequence_convergence(F, 1) == fa + 1
        @test isempty(convergence_failures(F, 1))
    end

    # the tensor product S^2 (x) M(Z/2,2) filtered by the degree of the first factor: E^1 = E^2 = E^infinity (trivial differentials), Kunneth
    A = truncate_degree(simplicial_set_chain_complex(sphere(2)), 6); B = truncate_degree(simplicial_set_chain_complex(moore(2, 2)), 6)
    T = tensor_product(A, B)
    F = filtered_complex(T, (n, id) -> Int(generator(interner(T, n), id).p))
    @test check_filtration(F, 6)
    @test [spectral_sequence_group(F, 1, p, q) for (p, q) in [(0, 0), (0, 2), (2, 0), (2, 2), (1, 1), (0, 1)]] == [ZG, AbelianGroup(0, [2]), ZG, AbelianGroup(0, [2]), OG, OG]
    @test isempty(convergence_failures(F, 4))
    @test [homology_group(T, n) for n in 0:4] == [ZG, OG, AbelianGroup(1, [2]), OG, AbelianGroup(0, [2])]
end

using Teocalli: bicomplex_total, bicomplex_spectral_sequence, build_morphism, make_combination, apply_to_generator

# the morphism of degree 0 with the given matrices (target rows x source columns) per degree
function matrix_morphism(S, T, mats::Dict)
    rule = (n, id) -> begin
        A = get(mats, n, zeros(Int, generator_count(T, n), generator_count(S, n)))
        make_combination(T, n, Tuple{Int,Int}[(i, A[i, id]) for i in 1:size(A, 1) if A[i, id] != 0])
    end
    return build_morphism(S, T, 0, rule; strategy = :generator, name = "m")
end

@time @testset "bicomplex spectral sequence of three columns" begin
    # C1: a1, a2 in degree 1; C2: b in degree 0, c1, c2 in degree 1 (d c1 = b); C3: d1, d2 in degree 0
    C1 = complex_from_matrices([0, 2, 0], [zeros(Int, 0, 2), zeros(Int, 2, 0)]; name = "chcm1")
    C2 = complex_from_matrices([1, 2, 0], [[1 0], zeros(Int, 2, 0)]; name = "chcm2")
    C3 = complex_from_matrices([2, 0], [zeros(Int, 2, 0)]; name = "chcm3")
    m1 = matrix_morphism(C2, C1, Dict(1 => [2 0; 0 2]))
    m2 = matrix_morphism(C3, C2, Dict(0 => [2 0]))
    F = bicomplex_spectral_sequence([m1, m2]; maxdeg = 4)
    C = F.C
    @test [generator_count(C, n) for n in 0:3] == [0, 3, 4, 0]
    @test Teocalli.check_dd(C, 3)
    @test [homology_group(C, n) for n in 0:2] == [OG, AbelianGroup(0, [2, 4]), ZG]
    @test isempty(convergence_failures(F, 1))
    # E^1_{p,q}: the homology of the columns: column 0 (a1, a2 in degree 1), column 1 (b dies, c1 dies; c2 survives in degree 1), column 2 (d1, d2 in degree 0)
    @test spectral_sequence_group(F, 1, 0, 1) == AbelianGroup(2, Int[]) && spectral_sequence_group(F, 1, 1, 1) == ZG && spectral_sequence_group(F, 1, 2, 0) == AbelianGroup(2, Int[]) && spectral_sequence_group(F, 1, 1, 0) == OG
    # d^1: E^1_{1,1} = Z c2 -> E^1_{0,1}: c2 -> 2 a2; E^1_{2,0} -> E^1_{1,0} = 0
    @test dr_map(F, 1, 1, 1).M == reshape([0, 2], 2, 1)
end

@testset "product_simplex_flin and abar_flin: the filtration indices of a product simplex and of a bar" begin
    using Teocalli: ProductSimplex, BarWord, BarGenerator, product_simplex_flin, abar_flin, abar_bidegree
    @test product_simplex_flin(5, ProductSimplex{Int32,Int32}(0b101, 3, 0, 4)) == 3
    @test product_simplex_flin(5, ProductSimplex{Int32,Int32}(0, 3, 0b11, 4)) == 5
    a = BarWord([BarGenerator(3, 1), BarGenerator(2, 4)])
    @test abar_bidegree(a) == (2, 3) && abar_flin(5, a) == 2 && abar_flin(4, a) == 0
end
