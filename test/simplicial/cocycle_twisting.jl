# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the twisting functions of the Whitehead fibrations: the general-n code (whitehead_simplex_rule) against the closed n = 2 formula
# (twisting_simplex_rule_formula), the twisting identities for n = 2, 3, 4 and pi = Z, Z/2, Z/3, the fundamental simplices, and the refusals.
using Test
using Teocalli
using Teocalli: AbstractSimplex, ClassifyingSimplex, EMZ1Generator, sphere, cartesian_product, simplicial_set_chain_complex, homology, interner, intern!, term_combination, input_model, face, mask, a_group_multiplication4, a_grin4, degenerate1,
    tw_a_simplex_rule3, SimplicialMorphism, k_z_1, k_z2_1, k_zp_1, classifying_space_group, twisting_simplex_rule, twisting_simplex_rule_formula, whitehead_simplex_rule, fundamental_geometric_simplex,
    kpi_identity, interesting_faces, geometric_simplex_cocycle, cocycle_gbar, cocycle_gbar_head, z_bar_abstract_simplex

# the group K(pi, n - 1) of a modulus
function fibre_group(modulus, n)
    G = modulus == 0 ? k_z_1().group : modulus == 2 ? k_z2_1().group : k_zp_1(modulus).group
    for _ in 2:n - 1
        G = classifying_space_group(G)
    end
    return G
end

# the raw simplicial set of the boundary of the (k+1)-simplex (the sphere S^k, all k + 2 vertices) and a coboundary of a pseudo-random cochain
raw_sphere(k) = input_model([Int32[j for j in 1:k + 2 if j != i] for i in 1:k + 2], :raw; name = "raw S^$k")
function coboundary(B, n, seed)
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

@testset "twisting functions of the Whitehead fibrations" begin
    @testset "general n at n = 2 is the n = 2 formula" begin
        B = cartesian_product(sphere(2), sphere(2)); CB = simplicial_set_chain_complex(B)
        H2 = homology(CB, 2)
        for i in 1:2, a in (1, 3), modulus in (0, 2)
            phi = H2.cocycles[i]
            chi = g -> a * phi(term_combination(2, intern!(interner(CB.graded_module, 2), g)))
            s1 = twisting_simplex_rule(B, chi; modulus); s2 = twisting_simplex_rule_formula(B, chi; modulus)
            @test all(s1(d, g) == s2(d, g) for d in 1:5 for g in B.basis(d))
        end
        # a coboundary on a base with many simplices
        R = raw_sphere(3)
        for modulus in (0, 2)
            chi = coboundary(R, 2, 11)
            s1 = twisting_simplex_rule(R, chi; modulus); s2 = twisting_simplex_rule_formula(R, chi; modulus)
            @test all(s1(d, g) == s2(d, g) for d in 1:3 for g in R.basis(d))
        end
    end

    @testset "fundamental simplices and interesting faces" begin
        @test fundamental_geometric_simplex(0, 1, 3) == [3] && fundamental_geometric_simplex(2, 1, 1) == 1
        g2 = fundamental_geometric_simplex(0, 2, 5)
        @test g2 == ClassifyingSimplex{EMZ1Generator}([AbstractSimplex{EMZ1Generator}(0, [5]), AbstractSimplex{EMZ1Generator}(0, Int[])])
        g3 = fundamental_geometric_simplex(0, 3, 5)
        @test length(g3.items) == 3 && g3.items[1] == AbstractSimplex(0, g2) && g3.items[2] == AbstractSimplex(mask(1), kpi_identity(0, 2)) && g3.items[3] == AbstractSimplex(0, kpi_identity(0, 2))
        B = sphere(3)
        # the n-faces of the 3-simplex of S^3 (n = 3: the simplex; n = 2: the C(3,2) = 3 faces with the key order of interesting_faces, all degenerate)
        @test interesting_faces(B, 3, 3, Int32(1)) == [(7, AbstractSimplex{Int32}(0, Int32(1)))]
        @test [k for (k, _) in interesting_faces(B, 2, 3, Int32(1))] == [3, 5, 6]
        @test [k for (k, _) in interesting_faces(B, 1, 3, Int32(1))] == [1, 2, 4]
        # a zero value gives the base point, a nonzero one the fundamental simplex
        @test cocycle_gbar_head(0, 3, 3, [(7, 0)]) == AbstractSimplex(mask(2), kpi_identity(0, 2)) && cocycle_gbar_head(0, 3, 3, [(7, 4)]) == AbstractSimplex(0, fundamental_geometric_simplex(0, 2, 4))
        @test cocycle_gbar_head(2, 3, 3, [(7, 6)]) == AbstractSimplex(mask(2), kpi_identity(2, 2)) && cocycle_gbar_head(3, 2, 2, [(3, 4)]) == AbstractSimplex(0, Int[1])
    end

    @testset "twisting identities, n = 2, 3, 4" begin
        # tau of a base simplex, the identities d_i tau = tau d_i (i <= m - 2), d_{m-1} tau(x) = tau(d_m x)^-1 tau(d_{m-1} x), tau s_i = s_i tau (i < m),
        # tau s_m = the unit, on the nondegenerate simplices of the base and their degeneracies
        cases = [(2, 3, 0), (2, 3, 2), (2, 3, 3), (3, 3, 0), (3, 3, 2), (3, 3, 3), (4, 4, 0), (4, 4, 2)]       # (n, k of the raw sphere S^k, modulus)
        for (n, k, modulus) in cases
            B = raw_sphere(k); G = fibre_group(modulus, n); bs = G.set.base_point
            for seed in (1, 2)
                phi = coboundary(B, n, seed + 10n)
                tau = SimplicialMorphism("tau", B, G.set, whitehead_simplex_rule(B, n, phi; modulus))
                T(a, m) = tw_a_simplex_rule3(tau, m, a, bs)
                nontrivial = false
                for m in 2:min(k, n + 1), g in B.basis(m)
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
                (n <= k && modulus != 3 || n == 2) && @test nontrivial
            end
        end
    end

    @testset "refusals" begin
        B = sphere(3)
        @test_throws ArgumentError whitehead_simplex_rule(B, 1, g -> 1)
        @test_throws ArgumentError whitehead_simplex_rule(B, 3, g -> 1; modulus = 1)
        @test_throws ArgumentError cocycle_gbar_head(0, 1, 3, [(1, 1), (2, 0), (4, 0)])
    end
end
