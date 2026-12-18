# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: products of simplicial groups and of K(pi, n): the tree of factors, the group laws of the product, the seven identities
# of the product's effective homology, its homology against the Kunneth formula, and the twisting identities of the product twisting function.
using Test
using Teocalli
using Teocalli: AbstractSimplex, ProductSimplex, AbelianGroup, k_z_1, k_zp_1, k_z, k_z2, k_zp, z_bar_abstract_simplex, product_complexes, product_group, fibre_product, fibre_space, fibre_kspace,
    fibre_moduli, product_simplex_rule, split_size, split_abstract_simplex, abstract_simplex_acrpr, group_law_failures, effective_homology_identity_failures, homology_group, kunneth, face, mask, degenerate1,
    a_group_multiplication4, a_grin4, tw_a_simplex_rule3, whitehead_simplex_rule, input_model, SimplicialMorphism, EMSpace, FibreProduct, kspace

pg_lists(alpha, n) = n == 0 ? [Int[]] : [vcat([a], r) for a in alpha for r in pg_lists(alpha, n - 1)]
pg_raw_sphere(k) = input_model([Int32[j for j in 1:k + 2 if j != i] for i in 1:k + 2], :raw; name = "raw S^$k")
function pg_coboundary(B, n, seed)
    psi = Dict{Any,Int}()
    rnd(g) = get!(psi, g) do; mod(hash((g, seed)), 5) - 2; end
    return function (g)
        s = 0
        for i in 0:n
            f = face(B, i, AbstractSimplex{typeof(g)}(0, g), n)
            f.degeneracy == 0 && (s += (iseven(i) ? 1 : -1) * rnd(f.geometric_simplex))
        end
        return s
    end
end

@testset "products of simplicial groups and of K(pi, n)" begin
    @testset "the tree of factors" begin
        @test [split_size(n) for n in 2:9] == [1, 2, 2, 4, 4, 4, 4, 8]
        @test split_size(22) == 16
        @test fibre_space([kspace(0, 2)]) === kspace(0, 2)
    end

    @testset "K(Z,1) x K(Z/3,1): the group laws, componentwise" begin
        K1 = k_z_1(); K3 = k_zp_1(3)
        pc = product_complexes(K1.group.set, K3.group.set; CX = K1.chains, CY = K3.chains)
        G = product_group(pc, K1.group, K3.group)
        T = ProductSimplex{Vector{Int},Vector{Int}}
        gbar(b) = Teocalli.g_bar_abstract_simplex(3, b)
        for m in 0:3
            simps = AbstractSimplex{T}[abstract_simplex_acrpr(z_bar_abstract_simplex(b1), gbar(b2)) for b1 in pg_lists([-1, 0, 1], m) for b2 in pg_lists([0, 1, 2], m)]
            m >= 2 && (simps = simps[1:(m == 2 ? 7 : 80):end])
            @test isempty(group_law_failures(G, m, simps))
        end
        a = abstract_simplex_acrpr(z_bar_abstract_simplex([1, 0, 2]), gbar([0, 2, 2])); b = abstract_simplex_acrpr(z_bar_abstract_simplex([0, 3, 4]), gbar([1, 1, 0]))
        a1, a2 = split_abstract_simplex(a); b1, b2 = split_abstract_simplex(b)
        @test a_group_multiplication4(G, 3, a, b) == abstract_simplex_acrpr(a_group_multiplication4(K1.group, 3, a1, b1), a_group_multiplication4(K3.group, 3, a2, b2))
        @test a_grin4(G, 3, a) == abstract_simplex_acrpr(a_grin4(K1.group, 3, a1), a_grin4(K3.group, 3, a2))
        # a product of one factor is that factor, and the sets must be those of the factors
        @test_throws ArgumentError product_group(pc, K3.group, K1.group)
    end

    @testset "K(Z,2) x K(Z/2,2): the effective homology" begin
        F = fibre_product(kspace(0, 2), kspace(2, 2))
        @test F isa FibreProduct && F.moduli == [0, 2] && F.n == 2 && F.effective_equivalence.left_complex === F.chains
        @test isempty(effective_homology_identity_failures(F.effective_equivalence, 3))
        HZ = [homology_group(kspace(0, 2).effective_equivalence.right_complex, p) for p in 0:6]; H2 = [homology_group(kspace(2, 2).effective_equivalence.right_complex, p) for p in 0:6]
        @test [homology_group(F.effective_equivalence.right_complex, n) for n in 0:6] == [kunneth(HZ, H2, n) for n in 0:6]
        @test HZ[1:5] == [AbelianGroup(1, Int[]), AbelianGroup(0, Int[]), AbelianGroup(1, Int[]), AbelianGroup(0, Int[]), AbelianGroup(1, Int[])]
        # the shared products are not rebuilt
        @test fibre_kspace([0, 2], 2) === fibre_kspace([0, 2], 2)
        @test fibre_kspace([2], 2) === kspace(2, 2)
    end

    @testset "three factors: K(Z,1)^3 and K(Z,1) x K(Z/2,1) x K(Z/3,1) by the tree" begin
        F = fibre_kspace([0, 0, 0], 1)
        @test F.moduli == [0, 0, 0]
        @test [homology_group(F.effective_equivalence.right_complex, n) for n in 0:4] == [AbelianGroup(1, Int[]), AbelianGroup(3, Int[]), AbelianGroup(3, Int[]), AbelianGroup(1, Int[]), AbelianGroup(0, Int[])]
        @test isempty(effective_homology_identity_failures(F.effective_equivalence, 3))
        G = fibre_kspace([0, 2, 3], 1)
        @test G.moduli == [0, 2, 3]
        # torus-like: H_1 = Z + Z/2 + Z/3 = Z + Z/6
        @test homology_group(G.effective_equivalence.right_complex, 1) == AbelianGroup(1, [6])
    end

    @testset "the product twisting function satisfies the twisting identities (n = 3, Z and Z/3 on raw S^3)" begin
        B = pg_raw_sphere(3); n = 3
        F = fibre_kspace([0, 3], n - 1)
        G = F.group; bs = G.set.base_point
        for seed in (1, 2)
            phi1 = pg_coboundary(B, n, seed + 10n); phi2 = pg_coboundary(B, n, seed + 100)
            tau = SimplicialMorphism("tau", B, G.set, product_simplex_rule([whitehead_simplex_rule(B, n, phi1; modulus = 0), whitehead_simplex_rule(B, n, phi2; modulus = 3)]))
            T(a, m) = tw_a_simplex_rule3(tau, m, a, bs)
            nontrivial = false
            for m in 2:3, g in B.basis(m)
                x = AbstractSimplex(0, g)
                t = T(x, m)
                nontrivial |= t.degeneracy != mask(m - 1)
                for i in 0:m - 2
                    @test face(G.set, i, t, m - 1) == T(face(B, i, x, m), m - 1)
                end
                @test face(G.set, m - 1, t, m - 1) == a_group_multiplication4(G, m - 2, a_grin4(G, m - 2, T(face(B, m, x, m), m - 1)), T(face(B, m - 1, x, m), m - 1))
                for i in 0:m - 1
                    @test T(degenerate1(i, x), m + 1) == degenerate1(i, t)
                end
                @test T(degenerate1(m, x), m + 1) == AbstractSimplex(mask(m), bs)
            end
            @test nontrivial
        end
    end
end
