# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Cartesian products of simplicial sets.
using Test
using Teocalli
using Teocalli: AbelianGroup, AbstractSimplex, ProductSimplex, sphere, moore, delta, simplicial_set_chain_complex, check_simplicial_set, homology_group, check_dd, generator_count, face,
    mask, cartesian_product, cartesian_product_counts, remove_bit, extract_common_degeneracy, kunneth, is_effective

@testset "Cartesian products" begin
    @testset "remove_bit and extract_common_degeneracy" begin
        @test remove_bit(0b1101, 2) == 0b101 && remove_bit(0b1011, 0) == 0b101 && remove_bit(0b1000, 3) == 0 && remove_bit(0b111, 1) == 0b11
        @test extract_common_degeneracy(0b101, 0b010) == (0, 0b101, 0b010)
        # 0b0110 and 0b1110 share bits 1 and 2: removing bit 2 then bit 1 from both
        @test extract_common_degeneracy(0b0110, 0b1110) == (0b0110, 0, 0b0010)
        # the common part is in the same positions as in the original operators, the rest is re-indexed
        d, a, b = extract_common_degeneracy(0b10110, 0b00110)
        @test d == 0b00110 && a == 0b100 && b == 0
        for _ in 1:50
            x = rand(0:255); y = rand(0:255)
            d, a, b = extract_common_degeneracy(x, y)
            @test d == x & y && count_ones(a) == count_ones(x) - count_ones(d) && count_ones(b) == count_ones(y) - count_ones(d) && a & b == 0
        end
    end

    @testset "small products, by hand" begin
        sq = cartesian_product(delta(1), delta(1))
        C = simplicial_set_chain_complex(sq)
        @test [generator_count(C, n) for n in 0:3] == [4, 5, 2, 0]                         # the square: 4 vertices, 5 edges, 2 triangles
        @test check_simplicial_set(sq, 4) && check_dd(C, 3)
        @test [homology_group(C, n) for n in 0:2] == [AbelianGroup(1, Int[]), AbelianGroup(0, Int[]), AbelianGroup(0, Int[])]
        prism = cartesian_product(delta(2), delta(1))
        Cp = simplicial_set_chain_complex(prism)
        @test [generator_count(Cp, n) for n in 0:4] == [6, 12, 10, 3, 0]                   # the prism Delta^2 x Delta^1: 6 vertices, 12 edges, 10 triangles, 3 tetrahedra
        # the base point and the order of a degree: (degeneracy1, degeneracy2) ascending
        @test prism.base_point == ProductSimplex(0, 1, 0, 1)
        b2 = Teocalli.basis(Cp.graded_module, 2)
        @test b2[1] == ProductSimplex(0, 7, 1, 3) && b2[end] == ProductSimplex(2, 6, 1, 3)             # the first and the last simplex of degree 2 in the basis order
        @test issorted(b2; lt = prism.lt)
        # the triangle (s_0 e, s_1 e) of the square (e the edge of Delta^1, vertices 1 = {0} and 2 = {1}) has the vertices
        # (0,0), (0,1), (1,1): d_0 = (e, s_0 v1), d_1 = (e, e), d_2 = (s_0 v0, e)
        tri = ProductSimplex(1, 3, 2, 3)
        faces = [Teocalli.cartesian_face(delta(1), delta(1), i, 2, tri) for i in 0:2]
        @test faces == [AbstractSimplex(0, ProductSimplex(0, 3, 1, 2)), AbstractSimplex(0, ProductSimplex(0, 3, 0, 3)), AbstractSimplex(0, ProductSimplex(1, 1, 0, 3))]
    end

    @testset "the simplicial identities and the counts" begin
        for (X, Y, N) in [(sphere(2), sphere(3), 6), (delta(2), delta(2), 4), (delta(3), delta(1), 5), (moore(2, 1), sphere(2), 5), (sphere(1), sphere(1), 4),
                          (moore(3, 3), moore(2, 1), 5), (delta(1), cartesian_product(delta(1), delta(1)), 4)]
            P = cartesian_product(X, Y)
            @test check_simplicial_set(P, N)
            C = simplicial_set_chain_complex(P)
            @test check_dd(C, N)
            nx = [generator_count(simplicial_set_chain_complex(X), n) for n in 0:N]; ny = [generator_count(simplicial_set_chain_complex(Y), n) for n in 0:N]
            @test [generator_count(C, n) for n in 0:N] == [cartesian_product_counts(nx, ny, n) for n in 0:N]
            for n in 0:min(N, 3), g in Teocalli.basis(C.graded_module, n)
                @test g.degeneracy1 & g.degeneracy2 == 0
            end
        end
        @test cartesian_product_counts([1, 0, 1], [1, 0, 0, 1], 5) == 10          # S^2 x S^3: C(5, 2)
    end

    @testset "homology is the Kunneth formula" begin
        Z, O = AbelianGroup(1, Int[]), AbelianGroup(0, Int[])
        hom(X, N) = [homology_group(simplicial_set_chain_complex(X), n) for n in 0:N]
        for (X, Y) in [(sphere(2), sphere(3)), (sphere(2), sphere(2)), (moore(2, 1), moore(2, 1)), (moore(3, 3), sphere(2)),
                       (sphere(1), moore(2, 1)), (delta(2), sphere(2))]
            P = cartesian_product(X, Y)
            N = 5
            @test hom(P, N) == [kunneth(hom(X, N), hom(Y, N), n) for n in 0:N]
        end
        @test hom(cartesian_product(sphere(2), sphere(3)), 6) == [Z, O, Z, Z, O, Z, O]
    end

    @testset "locally effective factors" begin
        P = cartesian_product(Teocalli.delta_infinity(), delta(1))
        @test !is_effective(P)
        @test face(P, 0, AbstractSimplex{ProductSimplex{Int,Int}}(0, ProductSimplex(0, 3, 0, 3)), 1).geometric_simplex isa ProductSimplex
    end
end
