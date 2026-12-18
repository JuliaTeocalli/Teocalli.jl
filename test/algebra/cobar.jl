# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the cobar construction of a 1-reduced coalgebra and its functoriality.
using Test
using Teocalli
using Teocalli: CobarGenerator, CobarWord, NULL_ALLP, cobar, vertical_cobar, cobar_horizontal_differential, cobar_equivalence, vertical_cobar_equivalence, vertical_cobar_reduction, simplicial_set_coalgebra, simplicial_set_chain_complex,
    input_model, sphere, check_dd, generator_count, homology_group, AbelianGroup, equivalence_of, minimal_reduction, equivalence_failures, reduction_failures, basis, dmatrix, moore, build_equivalence,
    suspension_simplicial_set_coalgebra, cobar_words, sphere_wedge, cartesian_product

cb_subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in cb_subsets(v - 1, k - 1)]
cb_sphere(d) = [collect(s) for s in cb_subsets(d + 2, d + 1)]
ranks(C, top) = [homology_group(C, n) for n in 0:top]
Z = AbelianGroup(1, Int[]); O = AbelianGroup(0, Int[])

@time @testset "cobar" begin
    @testset "words" begin
        C = simplicial_set_chain_complex(sphere(3))
        @test [length(cobar_words(C, n)) for n in 0:5] == [1, 0, 1, 0, 1, 0]            # y^k with y of degree 2
        @test cobar_words(C, 0) == [NULL_ALLP]
        W = simplicial_set_chain_complex(sphere_wedge(2, 2))
        @test [length(cobar_words(W, n)) for n in 0:5] == [2^n for n in 0:5]                  # words in two letters of degree 1
    end

    @testset "H(Omega S^n) = Z in degrees k(n-1)" begin
        for n in 2:4
            X = sphere(n); co = simplicial_set_coalgebra(X)
            B = cobar(co)
            @test check_dd(B, 6)
            h = ranks(B, 6)
            @test h == [(d % (n - 1) == 0) ? Z : O for d in 0:6]
        end
    end

    @testset "Omega (S^2 v S^2) and Omega (S^2 x S^2)" begin
        # H_*(Omega (S^2 v S^2)) = the tensor algebra on two classes of degree 1: rank 2^n; H_*(Omega (S^2 x S^2)) = H_*(Omega S^2)^(x)2: rank n + 1
        W = sphere_wedge(2, 2)
        B = cobar(simplicial_set_coalgebra(W))
        @test check_dd(B, 5)
        @test ranks(B, 5) == [AbelianGroup(2^n, Int[]) for n in 0:5]
        P = cartesian_product(sphere(2), sphere(2))
        BP = cobar(simplicial_set_coalgebra(P))
        @test check_dd(BP, 5)
        @test ranks(BP, 5) == [AbelianGroup(n + 1, Int[]) for n in 0:5]
    end

    @testset "not 1-reduced is refused" begin
        X = input_model(cb_sphere(1), :contractible)               # a circle: one 1-simplex
        @test_throws ArgumentError cobar(simplicial_set_coalgebra(X))
    end

    @testset "the reduction identities of the cobar construction of a reduction" begin
        for X in (sphere(3), cartesian_product(sphere(2), sphere(2)))
            C = simplicial_set_chain_complex(X)
            ρ = minimal_reduction(C, 4)
            R = vertical_cobar_reduction(ρ)
            @test isempty(reduction_failures(R, 0:5))
        end
    end

    @testset "the equivalence of the cobar construction" begin
        for (nm, X, top, N) in [("S^3", sphere(3), 3, 6), ("S^2xS^2", cartesian_product(sphere(2), sphere(2)), 4, 5), ("S^2", sphere(2), 2, 5)]
            C = simplicial_set_chain_complex(X)
            co = simplicial_set_coalgebra(X, C)
            ρ = minimal_reduction(C, top)
            E = equivalence_of(ρ)
            CE = cobar_equivalence(E, co)
            @test isempty(equivalence_failures(CE, 0:N))
            @test check_dd(CE.left_complex, N) && check_dd(CE.right_complex, N)
            @test all(n -> homology_group(CE.right_complex, n) == homology_group(CE.left_complex, n), 0:N)
        end
    end
end
