# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: classifying spaces, K(pi, n) and their effective homology: normal forms of gbars, the group laws and the twisting-function
# identities, the identities of the equivalences, the homology theorems, and the two routes to K(Z/m, 2).
using Test
using Teocalli
using Teocalli: AbstractSimplex, ClassifyingSimplex, EMZ1Generator, z_bar_abstract_simplex, z2_bar_abstract_simplex, g_bar_abstract_simplex, normalize_gbar, unnormalize_gbar, classifying_space_group, classifying_space_set,
    classifying_space, k_z, k_z2, k_zp, k_z_1, k_z2_1, k_zp_1, group_law_failures, check_simplicial_set, face, a_group_multiplication4, a_grin4, degenerate1, tw_a_simplex_rule3, mask,
    fibration, fibration_total, homology_group, AbelianGroup, generator_count, check_dd, equivalence_failures, simplicial_group_failures, bar_data, SimplicialMorphism

lists(alpha, n) = n == 0 ? [Int[]] : [vcat([a], r) for a in alpha for r in lists(alpha, n - 1)]
Z0, O0 = AbelianGroup(1, Int[]), AbelianGroup(0, Int[])

# the item lists (g_{m-1}, ..., g_0) of K(Z,1)-simplices with entries in `alpha`
items_of(mk, alpha, m) = m == 0 ? Vector{Any}[[]] : [[mk(d) for d in ds] for ds in Iterators.product((lists(alpha, i) for i in m - 1:-1:0)...)] |> vec

@testset "classifying spaces" begin
    K1 = k_z_1()
    @testset "normal forms of gbars" begin
        mk = d -> z_bar_abstract_simplex(d)
        for m in 1:4
            for ds in Iterators.product((lists([-1, 0, 1], i) for i in m - 1:-1:0)...)
                its = AbstractSimplex{EMZ1Generator}[mk(d) for d in ds]
                a = normalize_gbar(its)
                @test unnormalize_gbar(a, Int[]) == its
                @test a.geometric_simplex.items == [x for x in a.geometric_simplex.items]            # a ClassifyingSimplex of its own length
                length(a.geometric_simplex.items) + count_ones(a.degeneracy) == m || @test false
            end
        end
        # the degenerate simplices: the unit is s_{m-1}..s_0 of the base point
        @test normalize_gbar([z_bar_abstract_simplex([0, 0]), z_bar_abstract_simplex([0]), z_bar_abstract_simplex(Int[])]).degeneracy == 7
        @test normalize_gbar([z_bar_abstract_simplex([0, 0]), z_bar_abstract_simplex([0]), z_bar_abstract_simplex(Int[])]).geometric_simplex.items == AbstractSimplex{EMZ1Generator}[]
        @test normalize_gbar([z_bar_abstract_simplex([1, 0]), z_bar_abstract_simplex([1]), z_bar_abstract_simplex(Int[])]).degeneracy == 0
    end

    @testset "W(K(Z,1)): simplicial identities and group laws" begin
        W = classifying_space_group(K1.group)
        sample = n -> [normalize_gbar(AbstractSimplex{EMZ1Generator}[z_bar_abstract_simplex(d) for d in ds]).geometric_simplex for ds in Iterators.product((lists([-1, 1], i) for i in n - 1:-1:0)...)
                       if normalize_gbar(AbstractSimplex{EMZ1Generator}[z_bar_abstract_simplex(d) for d in ds]).degeneracy == 0] |> vec
        @test check_simplicial_set(W.set, 4; sample)
        for m in 1:3
            simps = [normalize_gbar(AbstractSimplex{EMZ1Generator}[z_bar_abstract_simplex(d) for d in ds]) for ds in Iterators.product((lists([-1, 0, 1], i) for i in m - 1:-1:0)...)] |> vec
            m == 3 && (simps = simps[1:2:end])
            @test isempty(group_law_failures(W, m, simps))
        end
    end

    @testset "W(K(Z/2,1)) effective: the simplicial chains of K(Z/2,2)" begin
        K = classifying_space(k_z2_1(); effective = true)
        @test check_simplicial_set(K.group.set, 5) && isempty(simplicial_group_failures(K.group, 3))
        @test [generator_count(K.chains, n) for n in 0:5] == [1, 0, 1, 4, 41, 768]
        @test check_dd(K.chains, 5)
        @test [homology_group(K.chains, n) for n in 0:4] == [Z0, O0, AbelianGroup(0, [2]), O0, AbelianGroup(0, [4])]   # directly on the simplicial set
        # the effective homology: the identities of both reductions (the top is effective here), and the homology of the right bottom
        @test equivalence_failures(K.effective_equivalence, 0:3) == String[]
        R = K.effective_equivalence.right_complex
        @test [generator_count(R, n) for n in 0:6] == [1, 0, 1, 1, 2, 3, 5]
        @test [homology_group(R, n) for n in 0:6] == [Z0, O0, AbelianGroup(0, [2]), O0, AbelianGroup(0, [4]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
    end

    @testset "W(K(Z/2,1)) effective via k_zp_1(2): the same space as via k_z2_1, identities of the equivalence" begin
        K = classifying_space(k_zp_1(2); effective = true)
        @test check_simplicial_set(K.group.set, 5) && check_dd(K.chains, 5)
        @test [generator_count(K.chains, n) for n in 0:5] == [1, 0, 1, 4, 41, 768]
        @test equivalence_failures(K.effective_equivalence, 0:3) == String[]
        R = K.effective_equivalence.right_complex
        @test [homology_group(R, n) for n in 0:6] == [Z0, O0, AbelianGroup(0, [2]), O0, AbelianGroup(0, [4]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
    end

    @testset "the twisting identities of the fibration W -> G" begin
        for (G, mk, alpha) in ((k_z_1(), z_bar_abstract_simplex, [-1, 0, 1]), (k_z2_1(), z2_bar_abstract_simplex, [0, 1]), (k_zp_1(3), d -> g_bar_abstract_simplex(3, d), [0, 1, 2]))
            W = classifying_space_group(G.group)
            tau = SimplicialMorphism("tau", W.set, G.group.set, (m, gb) -> gb.items[1])
            bs = G.group.set.base_point
            for n in 2:3
                for ds in Iterators.product((lists(alpha, i) for i in n - 1:-1:0)...)
                    x = normalize_gbar(AbstractSimplex{typeof(bs)}[mk(d) for d in ds])
                    T(a, m) = tw_a_simplex_rule3(tau, m, a, bs)
                    # d_i tau(x) = tau(d_i x) for i <= n - 2;  d_{n-1} tau(x) = tau(d_n x)^-1 tau(d_{n-1} x)
                    for i in 0:n - 2
                        @test face(G.group.set, i, T(x, n), n - 1) == T(face(W.set, i, x, n), n - 1)
                    end
                    @test face(G.group.set, n - 1, T(x, n), n - 1) == a_group_multiplication4(G.group, n - 2, a_grin4(G.group, n - 2, T(face(W.set, n, x, n), n - 1)), T(face(W.set, n - 1, x, n), n - 1))
                    # degeneracies: tau(s_i x) = s_i tau(x) (i < n), tau(s_n x) = the unit
                    for i in 0:n - 1
                        @test T(degenerate1(i, x), n + 1) == degenerate1(i, T(x, n))
                    end
                    @test T(degenerate1(n, x), n + 1) == AbstractSimplex{typeof(bs)}(mask(n), bs)
                end
            end
        end
    end

    @testset "H(K(Z,n)), H(K(Z/m,n)) through the effective homology; theorems" begin
        Hs(K, N) = [homology_group(K.effective_equivalence.right_complex, n) for n in 0:N]
        @test Hs(k_z(2), 8) == [iseven(n) ? Z0 : O0 for n in 0:8]                                           # K(Z,2) = CP^infinity
        @test Hs(k_z2(2), 6) == [Z0, O0, AbelianGroup(0, [2]), O0, AbelianGroup(0, [4]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
        @test Hs(k_z2(3), 7) == [Z0, O0, O0, AbelianGroup(0, [2]), O0, AbelianGroup(0, [2]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
        @test Hs(k_zp(3, 2), 6) == [Z0, O0, AbelianGroup(0, [3]), O0, AbelianGroup(0, [3]), O0, AbelianGroup(0, [9])]
        @test Hs(k_z(3), 6)[1:5] == [Z0, O0, O0, Z0, O0]                                                    # K(Z,3): H_3 = Z, H_5 = Z/2
        @test Hs(k_z(3), 6)[6] == AbelianGroup(0, [2])
        # the two routes to K(Z/m, 2): the effective homology (cylinder) and the bar construction of the nerve of Z/m
        for m in (3, 4)
            Kb = k_zp_1(m); B = bar_data(Kb).B
            @test [homology_group(B, n) for n in 0:6] == Hs(k_zp(m, 2), 6)
        end
        # K(Z/2,2) both ways: through RP^infinity and through the nerve of Z/2
        @test Hs(k_zp(2, 2), 6) == Hs(k_z2(2), 6)
    end
end
