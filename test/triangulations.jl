# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the embedded published triangulations (Triangulations.jl) against what their papers state (f-vector, group description, manifold
# property, homology), and the named spaces (real, stunted, complex and quaternionic projective spaces, em_space).
using Test
using Teocalli
using Teocalli: CP2_9_TABLE, cp2_9_facets, hp2_15_facets, cp3_30_facets, perm_from_cycles, simplex_orbit, simplicial_chain_complex, homology_group,
    AbelianGroup, real_projective_space, stunted_projective_space, complex_projective_space, quaternionic_projective_space, em_space, space_homology, pi1_status, to_dict, check_simplicial_set, real_projective_bar_model, Space, effective_homology, equivalence_failures

const Zt = AbelianGroup(1, Int[]); const Ot = AbelianGroup(0, Int[])

"The k-element subsets of the sorted list `v`."
subsets(v, k) = k == 0 ? [Int[]] : length(v) < k ? Vector{Int}[] : vcat([pushfirst!(s, v[1]) for s in subsets(v[2:end], k - 1)], subsets(v[2:end], k))
f_vector(fs) = [length(Set(s for f in fs for s in subsets(f, k))) for k in 1:length(fs[1])]
"Each face of codimension 1 lies in exactly two facets."
function pseudomanifold(fs)
    cnt = Dict{Vector{Int},Int}()
    for f in fs, i in eachindex(f)
        g = deleteat!(copy(f), i)
        cnt[g] = get(cnt, g, 0) + 1
    end
    return all(==(2), values(cnt))
end
"The reduced homology of the link of every vertex is that of the (d-1)-sphere (the complex is a homology manifold)."
function links_are_homology_spheres(fs)
    d = length(fs[1]) - 1
    for v in unique(reduce(vcat, fs))
        link = [filter(!=(v), f) for f in fs if v in f]
        C = simplicial_chain_complex(link)
        hs = [homology_group(C, q) for q in 0:d - 1]
        hs == [q == 0 || q == d - 1 ? Zt : Ot for q in 0:d - 1] || return false
    end
    return true
end
reduced_euler(hs) = sum((-1)^q * (h.free_rank) for (q, h) in enumerate(hs); init = 0)

@time @testset "triangulations" begin
    @testset "CP^2_9 (Kuhnel-Banchoff 1983)" begin
        fs = cp2_9_facets()
        @test length(CP2_9_TABLE) == 36 && length(unique(fs)) == 36
        # the printed table equals the orbits of 12459 and 12456 under G27 = <(147)(258)(369), (123)(465)> (p. 15)
        al = perm_from_cycles(9, [(1, 4, 7), (2, 5, 8), (3, 6, 9)]); be = perm_from_cycles(9, [(1, 2, 3), (4, 6, 5)])
        o1 = simplex_orbit([1, 2, 4, 5, 9], (al, be)); o2 = simplex_orbit([1, 2, 4, 5, 6], (al, be))
        @test length(o1) == 27 && length(o2) == 9 && sort!(collect(union(o1, o2))) == fs
        @test f_vector(fs) == [9, 36, 84, 90, 36]                      # 3-neighborly: every triple is a triangle
        @test pseudomanifold(fs) && links_are_homology_spheres(fs)
        C = simplicial_chain_complex(fs)
        @test [homology_group(C, q) for q in 0:4] == [Zt, Ot, Zt, Ot, Zt]
    end

    @testset "HP^2 = M^8_15 (Brehm-Kuhnel 1992, Gorodkov 2019)" begin
        fs = hp2_15_facets()
        @test length(fs) == 490
        @test f_vector(fs) == [15, 105, 455, 1365, 3003, 4515, 4230, 2205, 490]     # 5-neighborly
        @test pseudomanifold(fs) && links_are_homology_spheres(fs)
        # invariant under G_1 = <P, S> (its automorphism group)
        P = perm_from_cycles(15, Teocalli.BK_P); S = perm_from_cycles(15, Teocalli.BK_S)
        @test all(sort!([g[v] for v in f]) in Set(fs) for f in fs, g in (P, S))
    end

    @testset "CP^3_30 (Bagchi-Datta 2012)" begin
        fs = cp3_30_facets()
        @test length(Teocalli.CP3_30_BASIC) == 149 && length(fs) == 1756
        @test f_vector(fs) == [30, 362, 2066, 5810, 8470, 6146, 1756]
        @test pseudomanifold(fs) && links_are_homology_spheres(fs)
    end

    @testset "named spaces" begin
        @test space_homology(complex_projective_space(2), 5) == [Zt, Ot, Zt, Ot, Zt, Ot]
        @test space_homology(quaternionic_projective_space(2), 9) == [Zt, Ot, Ot, Ot, Zt, Ot, Ot, Ot, Zt, Ot]
        @test space_homology(complex_projective_space(3), 7) == [Zt, Ot, Zt, Ot, Zt, Ot, Zt, Ot]
        @test space_homology(complex_projective_space(1), 3) == [Zt, Ot, Zt, Ot] && space_homology(quaternionic_projective_space(1), 5) == [Zt, Ot, Ot, Ot, Zt, Ot]
        @test all(pi1_status(S) === :trivial for S in (complex_projective_space(1), complex_projective_space(2), complex_projective_space(3), quaternionic_projective_space(1), quaternionic_projective_space(2)))
        @test to_dict(complex_projective_space(2))["recipe"] == Any["complex_projective_space", 2] && complex_projective_space(2).facets == cp2_9_facets()
        @test_throws ArgumentError complex_projective_space(4)
        @test_throws ArgumentError quaternionic_projective_space(3)
        @test_throws ArgumentError complex_projective_space(0)
        # projective spaces: RP^n and RP^n/RP^m from real_projective_bar_model (its face identities hold for every stunted range)
        @test all(check_simplicial_set(real_projective_bar_model(k, l), l) for l in 2:9 for k in 1:l - 1)
        @test space_homology(real_projective_space(4), 5) == [Zt, AbelianGroup(0, [2]), Ot, AbelianGroup(0, [2]), Ot, Ot]
        @test pi1_status(real_projective_space(3)) === :nontrivial && pi1_status(stunted_projective_space(5, 2)) === :trivial
        @test stunted_projective_space(5, 0).name == "RP^5" && stunted_projective_space(5, 2).name == "RP^5/RP^2"
        @test_throws ArgumentError stunted_projective_space(3, 3)
        @test_throws ArgumentError real_projective_space(0)
        # K(pi, n)
        K = em_space(2, 2)
        @test space_homology(K, 4; route = :effective_homology) == [Zt, Ot, AbelianGroup(0, [2]), Ot, AbelianGroup(0, [4])]
        @test effective_homology(K).left_complex === K.chains && pi1_status(K) === :trivial && pi1_status(em_space(0, 1)) === :nontrivial
        @test space_homology(em_space(1, 3), 3; route = :effective_homology) == [Zt, Ot, Ot, Ot]      # the trivial group: the point
    end
end
