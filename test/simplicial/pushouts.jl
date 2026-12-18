# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: pushouts, wedge, join, smash, remove-covers and the pointed pushout.
using Test
using Teocalli
using Teocalli: SimplicialMorphism, AbstractSimplex, ProductSimplex, sphere, moore, delta, cartesian_product, simplicial_set_chain_complex, check_simplicial_set, check_dd, generator_count, homology_group, AbelianGroup, minimal_reduction, equivalence_of,
    equivalence_failures, reduction_failures, simplicial_pushout, pushout_equivalence, simplicial_pointed_pushout, pointed_pushout_equivalence, simplicial_wedge, simplicial_join, smash_product, point_simplicial_set,
    remove_covers, remove_covers_equivalence, product_complexes, suspension, mask, P0, P1, P2, connecting_edge

const ZG = AbelianGroup(1, Int[]); const OG = AbelianGroup(0, Int[])
trivial_map(u, Y) = SimplicialMorphism{Int32,eltype(Y.basis(0))}("triv", u, Y, (m, g) -> AbstractSimplex{eltype(Y.basis(0))}(0, Y.base_point))
const_map(X, u) = SimplicialMorphism{typeof(X).parameters[1],Int32}("const", X, u, (m, g) -> AbstractSimplex{Int32}(mask(m), u.base_point))
ranks(C, top) = [homology_group(C, n) for n in 0:top]

@time @testset "pushouts" begin
    u = point_simplicial_set()
    @testset "the point and the edge" begin
        @test generator_count(simplicial_set_chain_complex(u), 0) == 1 && generator_count(simplicial_set_chain_complex(u), 1) == 0
        C = simplicial_set_chain_complex(delta(1))
        @test [generator_count(C, n) for n in 0:2] == [2, 1, 0]
    end

    @testset "wedge, join, smash" begin
        W = simplicial_wedge(sphere(2), sphere(3))
        @test check_simplicial_set(W, 4)
        C = simplicial_set_chain_complex(W)
        @test [generator_count(C, n) for n in 0:4] == [2, 1, 1, 1, 0]
        @test ranks(C, 4) == [ZG, OG, ZG, ZG, OG]
        J = simplicial_join(sphere(2), sphere(2))
        @test check_simplicial_set(J, 5)
        @test ranks(simplicial_set_chain_complex(J), 6) == [ZG, OG, OG, OG, OG, ZG, OG]               # S^5
        Sm = smash_product(sphere(2), sphere(3))
        @test check_simplicial_set(Sm, 5)
        @test ranks(simplicial_set_chain_complex(Sm), 6) == [ZG, OG, OG, OG, OG, ZG, OG]
        # the join: H~_(n+1)(A * B) = sum_{i+j=n} H~_i(A) (x) H~_j(B) + Tor terms; here Z (x) Z/2 in degree 2 + 2 + 1 = 5
        J2 = simplicial_join(sphere(2), moore(2, 2))
        @test ranks(simplicial_set_chain_complex(J2), 7) == [ZG, OG, OG, OG, OG, AbelianGroup(0, [2]), OG, OG]
    end

    @testset "simplicial_pushout(* <- X -> *) is the unreduced suspension, simplicial_pushout(* <- X -> X) is contractible" begin
        for X in (sphere(2), moore(2, 2))
            f = const_map(X, u)
            P = simplicial_pushout(f, f)
            C = simplicial_set_chain_complex(P); CS = simplicial_set_chain_complex(suspension(X))
            @test check_simplicial_set(P, 4)
            for n in 1:4
                @test homology_group(C, n) == homology_group(CS, n)
            end
            @test homology_group(C, 0) == ZG
            id = Teocalli.identity_simplicial_morphism(X)
            Q = simplicial_pushout(const_map(X, u), id)
            CQ = simplicial_set_chain_complex(Q)
            @test ranks(CQ, 4) == [ZG, OG, OG, OG, OG]
        end
    end

    @testset "remove-covers of a point and of S^2" begin
        Cu = simplicial_set_chain_complex(u); Eu = equivalence_of(minimal_reduction(Cu, 0))
        pc = product_complexes(u, delta(1); CX = Cu); rc = remove_covers(u; pc)
        @test [generator_count(rc, n) for n in 0:2] == [0, 1, 0]
        @test isempty(equivalence_failures(remove_covers_equivalence(u, Eu; pc, rc), 0:2))
        X = sphere(2); CX = simplicial_set_chain_complex(X); EX = equivalence_of(minimal_reduction(CX, 2))
        pc = product_complexes(X, delta(1); CX = CX); rc = remove_covers(X; pc)
        @test [generator_count(rc, n) for n in 0:3] == [0, 1, 2, 3]
        E = remove_covers_equivalence(X, EX; pc, rc)
        @test isempty(equivalence_failures(E, 0:3))
        @test ranks(E.right_complex, 4) == [OG, ZG, OG, ZG, OG]                          # H_n(S^2 x I, S^2 x dI) = H_(n-1)(S^2)
    end

    @testset "the effective homology of a pushout: the seven identities" begin
        Cu = simplicial_set_chain_complex(u); Eu = equivalence_of(minimal_reduction(Cu, 0))
        for (nm, Y, Z, ty, tz) in [("S2 v S3", sphere(2), sphere(3), 2, 3), ("S2 v M(Z/2,2)", sphere(2), moore(2, 2), 2, 3)]
            CY = simplicial_set_chain_complex(Y); CZ = simplicial_set_chain_complex(Z)
            EY = equivalence_of(minimal_reduction(CY, ty)); EZ = equivalence_of(minimal_reduction(CZ, tz))
            f = trivial_map(u, Y); g = trivial_map(u, Z)
            P = simplicial_pushout(f, g)
            E = pushout_equivalence(f, g, Eu, EY, EZ; P)
            N = max(ty, tz) + 1
            @test isempty(equivalence_failures(E, 0:N))
            @test check_dd(E.top_complex, N)
            @test ranks(E.right_complex, N) == ranks(simplicial_set_chain_complex(P), N)
        end
        # a pushout over a space with a nontrivial cylinder: * <- S^2 -> S^2 (identity)
        X = sphere(2); CX = simplicial_set_chain_complex(X); EX = equivalence_of(minimal_reduction(CX, 2))
        f = const_map(X, u); g = Teocalli.identity_simplicial_morphism(X)
        P = simplicial_pushout(f, g)
        E = pushout_equivalence(f, g, EX, Eu, EX; P)
        @test isempty(equivalence_failures(E, 0:3))
        @test ranks(E.right_complex, 4) == [ZG, OG, OG, OG, OG]
    end

    @testset "the pointed pushout" begin
        Cu = simplicial_set_chain_complex(u); Eu = equivalence_of(minimal_reduction(Cu, 0))
        for (nm, Y, Z, ty, tz) in [("S2 v S3", sphere(2), sphere(3), 2, 3), ("S2 v M(Z/2,2)", sphere(2), moore(2, 2), 2, 3)]
            CY = simplicial_set_chain_complex(Y); CZ = simplicial_set_chain_complex(Z)
            EY = equivalence_of(minimal_reduction(CY, ty)); EZ = equivalence_of(minimal_reduction(CZ, tz))
            f = trivial_map(u, Y); g = trivial_map(u, Z)
            E, Q = pointed_pushout_equivalence(f, g, Eu, EY, EZ)
            N = max(ty, tz) + 1
            @test check_simplicial_set(Q, N)
            CQ = simplicial_set_chain_complex(Q)
            @test generator_count(CQ, 0) == 1 && generator_count(CQ, 1) == 0                          # one vertex and no 1-simplex: 1-reduced
            @test [generator_count(CQ, n) for n in 2:3] == [generator_count(CY, 2) + generator_count(CZ, 2), generator_count(CY, 3) + generator_count(CZ, 3)]
            @test isempty(equivalence_failures(E, 0:N))
            @test check_dd(CQ, N)
        end
    end
end
