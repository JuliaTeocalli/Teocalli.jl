# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: K(Z,1) and K(Z/2,1): group axioms, the face identities, the reduction C(K(Z,1)) => circle,
# the homology theorems.
using Test
using Teocalli
using Teocalli: AbstractSimplex, EMZ1Generator, z_bar_abstract_simplex, z_abstract_simplex_bar, z2_bar_abstract_simplex, z2_abstract_simplex_bar, k_z_1, k_z2_1, circle, em_z1_reduction, em_z1_effective_homology, real_projective_bar_model,
    group_law_failures, simplicial_group_failures, check_simplicial_set, simplicial_set_failures, reduction_failures, equivalence_failures, check_dd,
    minimal_reduction, minimal_homology, simplicial_set_chain_complex, sphere, AbelianGroup, face, mask, homology_group, interner, generator

# all lists of length n over the alphabet
lists(alpha, n) = n == 0 ? [Int[]] : [vcat([a], r) for a in alpha for r in lists(alpha, n - 1)]

@testset "K(Z,1) and K(Z/2,1)" begin
    @testset "bars and abstract simplices" begin
        for bar in [Int[], [0], [1, 0, -2], [0, 0, 3, 0], [2, 5, -1]]
            @test z_abstract_simplex_bar(z_bar_abstract_simplex(bar)) == bar
        end
        @test z_bar_abstract_simplex([1, 0, -2]) == AbstractSimplex{EMZ1Generator}(2, [1, -2])
        for bar in [Int[], [0], [1, 0, 1], [0, 0, 1, 0], [1, 1, 1]]
            @test z2_abstract_simplex_bar(z2_bar_abstract_simplex(bar)) == bar
        end
    end

    K1 = k_z_1()
    G1 = K1.group
    @testset "K(Z,1): faces" begin
        sample = n -> [b for b in lists([-2, -1, 1, 2], n)]
        @test check_simplicial_set(G1.set, 5; sample)
        # explicit faces
        @test face(G1.set, 0, z_bar_abstract_simplex([1, 2, 3]), 3) == z_bar_abstract_simplex([2, 3])
        @test face(G1.set, 3, z_bar_abstract_simplex([1, 2, 3]), 3) == z_bar_abstract_simplex([1, 2])
        @test face(G1.set, 1, z_bar_abstract_simplex([1, 2, 3]), 3) == z_bar_abstract_simplex([3, 3])
        @test face(G1.set, 1, z_bar_abstract_simplex([2, -2, 3]), 3) == z_bar_abstract_simplex([0, 3])     # a zero sum: s_0 of (3)
        @test face(G1.set, 2, z_bar_abstract_simplex([0, 4, -4]), 3) == z_bar_abstract_simplex([0, 0])
    end

    @testset "K(Z,1): group laws on random simplices of every dimension" begin
        for m in 0:3
            simps = [z_bar_abstract_simplex(b) for b in lists([-1, 0, 1], m)]
            m == 3 && (simps = simps[1:2:end])
            @test isempty(group_law_failures(G1, m, simps))
        end
        # the product of two nondegenerate simplices is the sum of the bars
        @test Teocalli.a_group_multiplication4(G1, 3, z_bar_abstract_simplex([1, 0, 2]), z_bar_abstract_simplex([0, 3, 4])) == z_bar_abstract_simplex([1, 3, 6])
        @test Teocalli.a_grin4(G1, 3, z_bar_abstract_simplex([1, 0, 2])) == z_bar_abstract_simplex([-1, 0, -2])
        @test_throws OverflowError Teocalli.a_group_multiplication4(G1, 1, z_bar_abstract_simplex([typemax(Int)]), z_bar_abstract_simplex([1]))
    end

    @testset "K(Z,1): the reduction C(K(Z,1)) => circle" begin
        E = K1.effective_equivalence
        top = n -> [b for b in lists([-3, -2, -1, 1, 2, 3], n)]
        @test isempty(reduction_failures(E.right_reduction, 0:4; top_gens = n -> n <= 3 ? top(n) : lists([-2, 1, 2], n)))
        @test isempty(reduction_failures(E.left_reduction, 0:3; top_gens = top, bottom_gens = top))
        @test E.right_complex.name == "circle" && E.left_complex === K1.chains
        @test check_dd(circle(), 3)
    end

    @testset "H(K(Z,1)) = H(S^1)" begin
        S1 = simplicial_set_chain_complex(sphere(1))
        hS = [homology_group(S1, n) for n in 0:3]
        hK = [homology_group(K1.effective_equivalence.right_complex, n) for n in 0:3]
        @test hS == [AbelianGroup(1, Int[]), AbelianGroup(1, Int[]), AbelianGroup(0, Int[]), AbelianGroup(0, Int[])]
        @test hK == hS
    end

    K2 = k_z2_1()
    G2 = K2.group
    @testset "K(Z/2,1) = RP^infinity" begin
        @test check_simplicial_set(G2.set, 8)
        @test isempty(simplicial_group_failures(G2, 5))
        @test check_dd(K2.chains, 8)
        @test [homology_group(K2.chains, n) for n in 0:8] == [AbelianGroup(1, Int[]); [isodd(n) ? AbelianGroup(0, [2]) : AbelianGroup(0, Int[]) for n in 1:8]]
        # the product is the sum of the 0/1 lists mod 2
        for m in 0:4, a in lists([0, 1], m), b in lists([0, 1], m)
            @test Teocalli.a_group_multiplication4(G2, m, z2_bar_abstract_simplex(a), z2_bar_abstract_simplex(b)) == z2_bar_abstract_simplex(mod.(a .+ b, 2))
        end
        @test equivalence_failures(K2.effective_equivalence, 0:6) == String[]
        @test real_projective_bar_model(2, 4).basis(1) == Int[] && real_projective_bar_model(2, 4).basis(3) == [3] && real_projective_bar_model(2, 4).basis(4) == Int[]
    end
end

isdefined(Main, :bar_group) || include(joinpath(@__DIR__, "twisted_fixture.jl"))

@testset "K(Z/m,1): the nerve of the cyclic group" begin
    for m in (2, 3, 4, 12)
        G = Teocalli.k_g_1_group(m)
        sample = n -> n <= 3 ? lists(collect(1:m - 1), n) : lists([1, m - 1], n)
        @test check_simplicial_set(G.set, 5; sample)
        for n in 0:3
            simps = [Teocalli.g_bar_abstract_simplex(m, b) for b in lists(m <= 4 ? collect(0:m - 1) : [0, 1, 5, 11], n)]
            @test isempty(group_law_failures(G, n, n == 3 && m == 4 ? simps[1:3:end] : simps))
        end
        @test length(G.set.basis(3)) == (m - 1)^3
        @test Teocalli.a_group_multiplication4(G, 2, Teocalli.g_bar_abstract_simplex(m, [1, m - 1]), Teocalli.g_bar_abstract_simplex(m, [m - 1, 1])) == Teocalli.g_bar_abstract_simplex(m, [0, 0])
        @test face(G.set, 1, Teocalli.g_bar_abstract_simplex(m, [1, m - 1, 2]), 3) == Teocalli.g_bar_abstract_simplex(m, [0, 2])
        @test face(G.set, 2, Teocalli.g_bar_abstract_simplex(m, [1, 1, 1]), 3) == Teocalli.g_bar_abstract_simplex(m, [1, 2 % m])
    end
    # the same simplicial group as the test fixture B(Z/p), generator by generator
    for p in (2, 3, 5)
        G = Teocalli.k_g_1_group(p); F = bar_group(p)
        code(a::AbstractSimplex) = AbstractSimplex{Int}(a.degeneracy, code_of(a.geometric_simplex, p))
        for n in 1:4, bar in lists(collect(1:p - 1), n)
            if p == 5 && n == 4; continue; end
            g = code_of(bar, p)
            for i in 0:n
                @test code(face(G.set, i, AbstractSimplex{Vector{Int}}(0, bar), n)) == face(F.set, i, AbstractSimplex{Int}(0, g), n)
            end
        end
        for n in 1:3, a in lists(collect(0:p - 1), n), b in lists(collect(0:p - 1), n)
            (p == 5 && n == 3) && continue
            @test code(Teocalli.a_group_multiplication4(G, n, Teocalli.g_bar_abstract_simplex(p, a), Teocalli.g_bar_abstract_simplex(p, b))) == Teocalli.a_group_multiplication4(F, n, normalize_bar(a, p), normalize_bar(b, p))
        end
    end
end
