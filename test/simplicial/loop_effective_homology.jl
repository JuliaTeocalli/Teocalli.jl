# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the twisted product X x_tau GX, its contraction, and the equivalence of the loop group.
using Test
using Random
using Teocalli
using Teocalli: AbstractSimplex, Loop, LoopPower, ProductSimplex, TensorGenerator, normalize_loop, loop_space, loop_fibration, abstract_simplex_loopabsm, tw_a_simplex_rule3, a_group_multiplication4, twisted_cartesian_product, cartesian_contraction, tensor_product_contraction,
    loop_space_equivalence, loop_space_effective_homology, simplicial_set_chain_complex, sphere, sphere_wedge, cartesian_product, mask, face, apowr_niloop, cobar_words, generator_count, interner, intern!, generator, basis,
    reduction_failures, equivalence_failures, homology_group, AbelianGroup, minimal_reduction, equivalence_of, differential_of_combination, differential_of_generator, apply, apply_to_generator, term_combination, zero_combination, terms,
    make_combination, fibration_total, check_dd, add_combinations, fibration_total_face, product_complexes, moore, degenerate1, nondegenerate

# nondegenerate-or-not loops of dimension m of the loop group of X: reduced words of letters (powers of simplices of dimension m + 1, last degeneracy excluded)
function lf_sample_loops(X, m, len; rng = Xoshiro(3), count = 30)
    G = typeof(X).parameters[1]
    letters = LoopPower{G}[]
    for n in 1:m + 1, g in X.basis(n)
        k = m + 1 - n
        for degeneracy in 0:(1 << (m + 1)) - 1
            (count_ones(degeneracy) == k && (degeneracy >> m) & 1 == 0) || continue
            for e in (1, -1, 2)
                push!(letters, LoopPower{G}(degeneracy, g, e))
            end
        end
    end
    out = AbstractSimplex{Loop{G}}[]
    isempty(letters) && return out
    for _ in 1:count
        w = LoopPower{G}[]
        for _ in 1:rand(rng, 0:len)
            w = apowr_niloop(letters[rand(rng, 1:length(letters))], w)
        end
        push!(out, normalize_loop(m, reverse(w)))
    end
    return unique(out)
end
lf_nondeg(X, m, len; kw...) = m == 0 ? Loop[Teocalli.null_loop(typeof(X).parameters[1])] : Loop[a.geometric_simplex for a in lf_sample_loops(X, m, len; kw...) if a.degeneracy == 0 && !isempty(a.geometric_simplex.list)]

# every abstract simplex of dimension n of X: nondegenerate generators under all degeneracy operators of the right number
function lf_abstract_simplices(X, n)
    G = typeof(X).parameters[1]
    out = AbstractSimplex{G}[]
    for d in 0:n, g in X.basis(d)
        for degeneracy in 0:(1 << n) - 1
            count_ones(degeneracy) == n - d && push!(out, AbstractSimplex{G}(degeneracy, g))
        end
    end
    return out
end

# generators of the top complexes (B (x) (C (x) CG)) of degree n with loops from `loops(r)`
function lf_top_gens(d, loops, n)
    out = TensorGenerator[]
    for p in 0:n
        for iw in 1:generator_count(d.B, p), q in 0:n - p, ix in 1:generator_count(d.C, q)
            r = n - p - q
            for lp in loops(r)
                idg = intern!(interner(d.pc.CY, r), lp)
                iu = intern!(interner(d.pc.TP.graded_module, n - p), TensorGenerator(Int32(q), Int32(ix), idg))
                push!(out, TensorGenerator(Int32(p), Int32(iw), iu))
            end
        end
    end
    return out
end

@time @testset "loop space equivalence" begin
    @testset "abstract_simplex_loopabsm is tau(x) . loop" begin
        for X in (sphere(2), sphere_wedge(2, 3), moore(2, 2))
            GX = loop_space(X); fib = loop_fibration(X, GX)
            G = typeof(X).parameters[1]
            for dimension in 2:3
                loops = lf_sample_loops(X, dimension - 1, 3)
                for a in lf_abstract_simplices(X, dimension), l in loops
                    ((a.degeneracy >> (dimension - 1)) & 1 == 0 || true) || continue
                    want = a_group_multiplication4(GX, dimension - 1, tw_a_simplex_rule3(fib.twist, dimension, a, GX.set.base_point), l)
                    @test abstract_simplex_loopabsm(X, dimension, a, l) == want
                end
            end
        end
    end

    @testset "the contraction of the twisted product: d h + h d = 1 (degrees >= 1) on $nm" for (nm, X) in [("S^2", sphere(2)), ("S^3", sphere(3)), ("S^2 v S^3", sphere_wedge(2, 3)), ("M(Z/2,2)", moore(2, 2))]
        GX = loop_space(X); fib = loop_fibration(X, GX)
        total = simplicial_set_chain_complex(fibration_total(fib))
        h = cartesian_contraction(X, total)
        G = typeof(X).parameters[1]
        nchecked = 0
        for n in 1:3
            loops = lf_sample_loops(X, n, 3)
            for a in lf_abstract_simplices(X, n), l in loops
                (a.degeneracy & l.degeneracy) == 0 || continue
                c = ProductSimplex{G,Loop{G}}(a.degeneracy, a.geometric_simplex, l.degeneracy, l.geometric_simplex)
                id = intern!(interner(total, n), c)
                x = term_combination(n, id)
                lhs = add_combinations(differential_of_combination(total, apply(h, x)), apply(h, differential_of_combination(total, x)))
                @test lhs == x
                nchecked += 1
            end
        end
        @test nchecked > 0
        # degree 0: d h (v) = 0
        v = term_combination(0, intern!(interner(total, 0), ProductSimplex{G,Loop{G}}(0, X.base_point, 0, GX.set.base_point)))
        @test iszero(differential_of_combination(total, apply(h, v)))
    end

    @testset "the identities of both reductions and of the equivalence on $nm" for (nm, X, N) in [("S^2", sphere(2), 3), ("S^3", sphere(3), 4), ("S^2 v S^2", sphere_wedge(2, 2), 3), ("M(Z/2,2)", moore(2, 2), 3)]
        C = simplicial_set_chain_complex(X)
        d = loop_space_equivalence(X; C = C, cobar_basis = true)      # the identities run over every generator of Cobar(C(X)): its basis
        loops = r -> lf_nondeg(X, r, 3)
        tg = n -> lf_top_gens(d, loops, n)
        for ρ in (d.pre_left, d.left)
            @test isempty(reduction_failures(ρ, 0:N; top_gens = tg, bottom_gens = r -> loops(r)))
        end
        for ρ in (d.pre_right, d.right)
            @test isempty(reduction_failures(ρ, 0:N; top_gens = tg))
        end
        # the two tops are the same complex: d^2 = 0 on them, and the same differential
        for n in 1:N, g in tg(n)
            i1 = intern!(interner(d.left.top_complex, n), g); i2 = intern!(interner(d.right.top_complex, n), g)
            @test differential_of_generator(d.left.top_complex, n, i1) == differential_of_generator(d.right.top_complex, n, i2)
            n >= 2 && @test iszero(differential_of_combination(d.left.top_complex, differential_of_generator(d.left.top_complex, n, i1)))
        end
    end

    @testset "the effective homology of Omega X" begin
        for (nm, X, top, want) in [("S^2", sphere(2), 2, n -> AbelianGroup(1, Int[])),
                                   ("S^3", sphere(3), 3, n -> iseven(n) ? AbelianGroup(1, Int[]) : AbelianGroup(0, Int[])),
                                   ("S^4", sphere(4), 4, n -> n % 3 == 0 ? AbelianGroup(1, Int[]) : AbelianGroup(0, Int[]))]
            C = simplicial_set_chain_complex(X)
            E = equivalence_of(minimal_reduction(C, top))
            F = loop_space_effective_homology(X, E)
            @test [homology_group(F.right_complex, n) for n in 0:7] == [want(n) for n in 0:7]
        end
        # H_*(Omega (S^2 x S^2)): ranks n + 1; Omega (S^2 v S^2): 2^n
        P = cartesian_product(sphere(2), sphere(2))
        CP = simplicial_set_chain_complex(P)
        FP = loop_space_effective_homology(P, equivalence_of(minimal_reduction(CP, 4)))
        @test [homology_group(FP.right_complex, n) for n in 0:5] == [AbelianGroup(n + 1, Int[]) for n in 0:5]
        W = sphere_wedge(2, 2); CW = simplicial_set_chain_complex(W)
        FW = loop_space_effective_homology(W, equivalence_of(minimal_reduction(CW, 2)))
        @test [homology_group(FW.right_complex, n) for n in 0:5] == [AbelianGroup(2^n, Int[]) for n in 0:5]
    end
end
