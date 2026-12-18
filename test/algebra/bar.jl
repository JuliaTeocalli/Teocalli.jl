# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the bar construction: d^2 = 0 for both differentials, the theorem H(bar C(K(pi,1))) = H(K(pi,2)),
# the identities of the bar of an equivalence.
using Test
lists(alpha, n) = n == 0 ? [Int[]] : [vcat([a], r) for a in alpha for r in lists(alpha, n - 1)]
using Teocalli
using Teocalli: BarWord, BarGenerator, Algebra, vertical_bar, bar, bar_horizontal_differential, group_algebra, k_z_1, k_z2_1, k_g_1_group, EMSpace, simplicial_set_chain_complex,
    equivalence_failures, reduction_failures, check_dd, homology_group, AbelianGroup, intern!, interner, generator, differential_of_generator, differential_of_combination, term_combination,
    perturbed, apply, apply_to_generator, trivial_equivalence, abar_degree, is_effective, generator_count, dmatrix, add_combinations, trivial_reduction, build_equivalence, EMZ1Generator

# d d = 0 on the given generators (Abars) of the complex `B`
function dd_failures(B, gens_by_deg)
    bad = 0
    for (n, gs) in gens_by_deg, a in gs
        id = intern!(interner(B.graded_module, n), a)
        differential_of_combination(B, differential_of_generator(B, n, id)) == Teocalli.zero_combination(n - 2) || (bad += 1)
    end
    return bad
end

@testset "bar construction" begin
    @testset "K(Z/2,1): H(bar C(K(Z/2,1))) = H(K(Z/2,2))" begin
        K = k_z2_1(); A = group_algebra(K)
        VB = vertical_bar(K.chains); B = bar(A, VB)
        @test is_effective(B) && check_dd(VB, 7) && check_dd(B, 7)
        @test [generator_count(B, n) for n in 0:7] == [1, 0, 1, 1, 2, 3, 5, 8]          # one bar [a_1|..|a_k] per composition of n into parts >= 2
        H = [homology_group(B, n) for n in 0:6]
        Z, O = AbelianGroup(1, Int[]), AbelianGroup(0, Int[])
        @test H == [Z, O, AbelianGroup(0, [2]), O, AbelianGroup(0, [4]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
        # the horizontal differential is the perturbation: B has the graded module of VB
        @test B.graded_module === VB.graded_module
    end

    @testset "K(Z,1): bar of the equivalence, H = Z in even degrees (= H(K(Z,2)))" begin
        K = k_z_1(); A = group_algebra(K)
        E = bar(K.effective_equivalence, A)
        R = E.right_complex
        @test is_effective(R) && check_dd(R, 8)
        Z, O = AbelianGroup(1, Int[]), AbelianGroup(0, Int[])
        @test [homology_group(R, n) for n in 0:8] == [iseven(n) ? Z : O for n in 0:8]
        # sampled bars [a_1|..|a_k] of K(Z,1) of total degree n with entries in `vals`
        vals = [-1, 1, 2]
        function samples(n)
            out = BarWord[]; acc = BarGenerator[]
            function rec(rem)
                rem == 0 && (push!(out, BarWord(copy(acc))); return)
                for e in 2:rem
                    (rem - e == 0 || rem - e >= 2) || continue
                    for bar in lists(vals, e - 1)
                        push!(acc, BarGenerator(e, intern!(interner(K.chains.graded_module, e - 1), bar))); rec(rem - e); pop!(acc)
                    end
                end
            end
            n == 0 ? [BarWord(BarGenerator[])] : n < 2 ? BarWord[] : (rec(n); out)
        end
        @test dd_failures(E.top_complex, [(n, samples(n)) for n in 2:5]) == 0
        @test equivalence_failures(E, 0:5; top_gens = samples, left_gens = samples) == String[]
        # the right bottom is the bar of the circle with the transported differential: its generators are the bars of s1
        @test [generator_count(R, n) for n in 0:6] == [1, 0, 1, 0, 1, 0, 1]
    end

    @testset "bar of the cylinder equivalence: the top is the cylinder modulo Q, all seven identities hold" begin
        # The cylinder of K(Z/m,1), m >= 2, has two generators in degree 0 (s0, c0) and sigma in degree 1 with d sigma = c0 - s0, and its homotopies are
        # nonzero on a degree 0 generator, so the quotient by degree 0 that the vertical bar takes would not be a reduction
        # (gf + dh + hd != 1 on a few bars of degrees 2 and 4). The top of K.effective_equivalence is therefore T/Q, Q = span{sigma, s0 - c0}: reduced, so the bar is one.
        for m in (2, 3, 4, 12)
            K = k_zp_1(m)
            E = bar(K.effective_equivalence, group_algebra(K))
            top = m == 12 ? 3 : 4
            @test equivalence_failures(E, 0:top; limit = 100) == String[]
        end
        K = k_zp_1(3)
        # the homotopies of the descended reductions are zero on the degree 0 generator, which is what the vertical bar needs
        @test all(iszero(apply(h, term_combination(0, 1))) for h in (K.effective_equivalence.left_reduction.h, K.effective_equivalence.right_reduction.h))
        @test generator_count(K.effective_equivalence.top_complex, 0) == 1
    end
end
