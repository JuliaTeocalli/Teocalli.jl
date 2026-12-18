# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: simplicial sets, finite simplicial sets, the normalized chain complex, simplicial morphisms.
using Test
using Teocalli
using Teocalli: AbstractSimplex, mask, FiniteCell, finite_simplicial_set, simplicial_set_chain_complex, simplicial_set_failures, check_simplicial_set, face, SimplicialMorphism,
    simplicial_morphism_chain_map, identity_simplicial_morphism, apply, homology_group, AbelianGroup, check_dd, dmatrix, generator_count, differential_of_generator, term_combination, zero_combination,
    degeneracy_ext_int, is_degenerate, simplicial_set, differential_of_combination, generator_count, apply_to_generator

G(r, t...) = AbelianGroup(r, collect(Int, t))
cell(name, dim, faces...) = FiniteCell(name, dim, [(f isa Tuple ? (collect(Int, f[1]), f[2]) : (Int[], f)) for f in faces])

# S^1 with one vertex and one edge; the 2-skeleton of RP^2 (one vertex, one edge, T with faces E, s0 V, E, so d T = 2 E)
ss_circle() = finite_simplicial_set(["V"], [cell("E", 1, "V", "V")]; name = "S1")
ss_rp2() = finite_simplicial_set(["V"], [cell("E", 1, "V", "V"), cell("T", 2, "E", "V", "E")]; name = "RP2")
ss_triangle() = finite_simplicial_set(["a", "b", "c"], [cell("ab", 1, "b", "a"), cell("bc", 1, "c", "b"), cell("ac", 1, "c", "a")]; name = "triangle")

@testset "simplicial sets" begin
    @testset "finite simplicial sets and their chain complexes" begin
        for (X, N, H) in [(ss_circle(), 1, [G(1), G(1)]), (ss_rp2(), 2, [G(1), G(0, 2), G(0)]), (ss_triangle(), 1, [G(1), G(1)])]
            C = simplicial_set_chain_complex(X)
            @test check_simplicial_set(X, N) && check_dd(C, N)
            @test [homology_group(C, n) for n in 0:N] == H
        end
        X = ss_rp2(); C = simplicial_set_chain_complex(X)
        @test [generator_count(C, n) for n in 0:3] == [1, 1, 1, 0]
        @test Matrix(dmatrix(C, 2)) == reshape([2], 1, 1) && Matrix(dmatrix(C, 1)) == reshape([0], 1, 1)
        # the face of T that is the degenerate vertex: face index 1, and the missing faces are padded with the base point
        @test X.face(1, 2, Int32(1)) == AbstractSimplex{Int32}(1, Int32(1)) && X.face(0, 2, Int32(1)) == AbstractSimplex{Int32}(0, Int32(1))
        Y = finite_simplicial_set(["V"], [cell("E", 1, "V", "V"), cell("T", 2, "E")])
        @test Y.face(2, 2, Int32(1)) == AbstractSimplex{Int32}(mask(1), Int32(1))
    end

    @testset "faces of degenerate simplices" begin
        X = ss_rp2()
        s0E = AbstractSimplex{Int32}(degeneracy_ext_int([0]), Int32(1))                  # s_0 E, a degenerate 2-simplex over E
        @test face(X, 0, s0E, 2) == AbstractSimplex{Int32}(0, Int32(1)) && face(X, 1, s0E, 2) == AbstractSimplex{Int32}(0, Int32(1))
        @test face(X, 2, s0E, 2) == AbstractSimplex{Int32}(1, Int32(1))             # d_2 s_0 E = s_0 d_1 E = s_0 V
        T = AbstractSimplex{Int32}(0, Int32(1))
        @test face(X, 1, T, 2) == AbstractSimplex{Int32}(1, Int32(1)) && is_degenerate(face(X, 1, T, 2))
        # faces of a face: simplicial identities on the 3-simplex s_0 T over T
        s0T = AbstractSimplex{Int32}(1, Int32(1))
        @test all(face(X, i, face(X, j, s0T, 3), 2) == face(X, j - 1, face(X, i, s0T, 3), 2) for j in 1:3 for i in 0:j - 1)
    end

    @testset "check_simplicial_set catches a broken face table" begin
        bad = finite_simplicial_set(["a", "b"], [cell("e", 1, "b", "a"), cell("T", 2, "e", "e", "e")])
        @test !check_simplicial_set(bad, 2) && !isempty(simplicial_set_failures(bad, 2))
        @test_throws ArgumentError finite_simplicial_set(["a"], [cell("e", 1, "z", "a")])                      # absent face
        @test_throws ArgumentError finite_simplicial_set(["a", "a"], FiniteCell[])                             # duplicate name
        @test_throws ArgumentError finite_simplicial_set(["a"], [cell("e", 1, "a", "a"), cell("T", 2, ([0, 1], "e"), "a", "a")])   # wrong dimension
    end

    @testset "simplicial morphisms" begin
        X = ss_triangle(); Y = ss_circle()
        CX = simplicial_set_chain_complex(X); CY = simplicial_set_chain_complex(Y)
        idm = simplicial_morphism_chain_map(identity_simplicial_morphism(X), CX, CX)
        @test all(apply_to_generator(idm, 1, i) == term_combination(1, i) for i in 1:3)
        # all vertices to V, ab -> E, bc -> s_0 V (degenerate), ac -> E
        f = SimplicialMorphism{Int32,Int32}("collapse", X, Y, (m, g) -> m == 0 ? AbstractSimplex{Int32}(0, Int32(1)) :
                                            (g == 2 ? AbstractSimplex{Int32}(1, Int32(1)) : AbstractSimplex{Int32}(0, Int32(1))))
        fm = simplicial_morphism_chain_map(f, CX, CY)
        @test iszero(apply_to_generator(fm, 1, 2)) && apply_to_generator(fm, 1, 1) == term_combination(1, 1) && apply_to_generator(fm, 1, 3) == term_combination(1, 1)
        @test all(differential_of_combination(CY, apply_to_generator(fm, n, i)) == apply(fm, differential_of_generator(CX, n, i)) for n in 1:1 for i in 1:3)
        # a degenerate abstract simplex: eta_0 over bc (dimension 2) goes to eta_0 on the image s_0 V, i.e. the operator eta_1 eta_0 = 3
        @test apply(f, AbstractSimplex{Int32}(1, Int32(2)), 2) == AbstractSimplex{Int32}(3, Int32(1))
        @test apply(f, AbstractSimplex{Int32}(1, Int32(1)), 2) == AbstractSimplex{Int32}(1, Int32(1))             # eta_0 over ab: eta_0 E
    end
end
