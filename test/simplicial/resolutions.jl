# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the resolutions of Z over Z[Z/m], the comparison maps, the mapping cylinder and K(Z/m,1) with its effective homology.
using Test
using Teocalli
using Teocalli: bar_resolution, cyclic_resolution, comparison_map, comparison_homotopy, zg_boundary, zg_lift, zg_zlift, zg_addto!, zg_shift,
    ZGEl, k_zp_1, cylinder, cylinder_reductions, em_zp1_effective_homology, cyclic_zcomplex, k_g_1_group, simplicial_set_chain_complex, reduction_failures,
    equivalence_failures, homology_group, AbelianGroup, check_dd, is_effective, generator_count, em_zp_1_cylinder, cylinder_quotient, cylq_conditions,
    cylq_descend, build_reduction, build_morphism, apply_to_generator, term_combination, differential_of_generator, intern!, interner, generator, basis

lists(alpha, n) = n == 0 ? [Int[]] : [vcat([a], r) for a in alpha for r in lists(alpha, n - 1)]

@testset "resolutions and K(Z/m,1)" begin
    for m in (2, 3, 4, 5)
        bar, cyc = bar_resolution(m), cyclic_resolution(m)
        bar_gens = n -> lists(collect(1:m - 1), n)
        @testset "m = $m: the resolutions" begin
            for (res, gens) in ((bar, bar_gens), (cyc, n -> [n]))
                for n in 0:(m <= 3 ? 4 : 3), x in gens(n), g in 0:m - 1
                    el = ZGEl{typeof(x)}((g, x) => 1)
                    @test isempty(zg_boundary(res, zg_boundary(res, el)))
                    # contracting homotopy of the augmented complex: d h + h d = 1 - g f
                    dh = zg_boundary(res, res.h(g, x))
                    hd = zg_zlift(res.h, zg_boundary(res, el), typeof(x))
                    tot = ZGEl{typeof(x)}(); zg_addto!(tot, dh, 1); zg_addto!(tot, hd, 1)
                    want = copy(el); n == 0 && zg_addto!(want, ZGEl{typeof(x)}((0, res.e0) => 1), -1)
                    @test tot == want
                end
            end
        end
        @testset "m = $m: comparison maps and homotopies" begin
            F = comparison_map(bar, cyc); N = comparison_map(cyc, bar)
            Hb = comparison_homotopy(bar, cyc, F, N); Hc = comparison_homotopy(cyc, bar, N, F)
            for n in 0:(m <= 3 ? 4 : 3)
                for x in bar_gens(n)
                    @test zg_boundary(cyc, F(x)) == zg_lift(m, F, zg_boundary(bar, ZGEl{Vector{Int}}((0, x) => 1)), Int)     # F is a chain map
                    # d H + H d = 1 - N F on bar
                    lhs = zg_boundary(bar, Hb(x)); zg_addto!(lhs, zg_lift(m, Hb, bar.d(x), Vector{Int}), 1)
                    rhs = ZGEl{Vector{Int}}((0, x) => 1); zg_addto!(rhs, zg_lift(m, N, F(x), Vector{Int}), -1)
                    @test lhs == rhs
                end
                for x in (n,)
                    @test zg_boundary(bar, N(x)) == zg_lift(m, N, zg_boundary(cyc, ZGEl{Int}((0, x) => 1)), Vector{Int})
                    lhs = zg_boundary(cyc, Hc(x)); zg_addto!(lhs, zg_lift(m, Hc, cyc.d(x), Int), 1)
                    rhs = ZGEl{Int}((0, x) => 1); zg_addto!(rhs, zg_lift(m, F, N(x), Int), -1)
                    @test lhs == rhs
                end
            end
        end
    end

    for m in (2, 3, 4, 12)
        @testset "m = $m: the cylinder reductions and the effective homology" begin
            K = k_zp_1(m)
            E = K.effective_equivalence
            top = m == 12 ? 3 : m == 4 ? 4 : 5
            @test is_effective(E.top_complex) && is_effective(E.right_complex)
            @test check_dd(E.top_complex, top + 1)
            @test equivalence_failures(E, 0:top) == String[]
            @test [generator_count(E.right_complex, n) for n in 0:top] == ones(Int, top + 1)
            Z = AbelianGroup(1, Int[])
            @test [homology_group(E.right_complex, n) for n in 0:6] == [Z; [isodd(n) ? AbelianGroup(0, [m]) : AbelianGroup(0, Int[]) for n in 1:6]]
            if m <= 4
                # the other route: the homology of the bar complex itself
                @test [homology_group(K.chains, n) for n in 0:(m == 2 ? 8 : 6)] == [Z; [isodd(n) ? AbelianGroup(0, [m]) : AbelianGroup(0, Int[]) for n in 1:(m == 2 ? 8 : 6)]]
            end
        end
    end

    # the quotient of the cylinder by Q = span{sigma, s0 - c0} (the top of the effective homology of K(Z/m,1))
    for m in (2, 3, 4, 12)
        @testset "m = $m: the cylinder modulo Q" begin
            K = k_zp_1(m)
            cyl, left_reduction, right_reduction, f = em_zp_1_cylinder(m, K.chains)
            top = m == 12 ? 3 : 4
            # the cylinder itself: the seven identities of both reductions (so the top of the descent is a reduction of reductions)
            @test reduction_failures(left_reduction, 0:top) == String[] && reduction_failures(right_reduction, 0:top) == String[]
            Q = cylinder_quotient(f, cyl)
            # the conditions of the descent: f(Q) = 0, h(sigma) = 0, h(s0 - c0) in span(sigma); both reductions
            @test isempty(cylq_conditions(Q, left_reduction)) && isempty(cylq_conditions(Q, right_reduction))
            # Q is a subcomplex with d sigma = c0 - s0 (checked by cylinder_quotient), and the quotient is reduced: q_0 = Z, and d = 0 into degree 0
            @test generator_count(Q.q, 0) == 1 && generator_count(Q.q, 1) == generator_count(cyl, 1) - 1 && generator_count(Q.q, 2) == generator_count(cyl, 2)
            @test all(iszero(differential_of_generator(Q.q, 1, id)) for id in 1:generator_count(Q.q, 1))
            @test check_dd(Q.q, top + 1)
            # the descended reductions are those of K.effective_equivalence, and satisfy the seven identities (top and bottom generators of each degree)
            E = K.effective_equivalence
            @test E.top_complex === E.left_reduction.top_complex === E.right_reduction.top_complex && E.top_complex.name == Q.q.name
            @test equivalence_failures(E, 0:top) == String[]
            # the conditions are checked: a homotopy that does not vanish on sigma does not descend
            sig = intern!(interner(cyl.graded_module, 1), Q.sigma)
            h2 = build_morphism(cyl, cyl, 1, (n, id) -> (n == 1 && id == sig) ? term_combination(2, 1) : apply_to_generator(left_reduction.h, n, id); name = "h2")
            bad = build_reduction(cyl, left_reduction.bottom_complex, left_reduction.f, left_reduction.g, h2; name = "bad")
            @test cylq_conditions(Q, bad) == ["h(sigma) != 0"]
            @test_throws ArgumentError cylq_descend(Q, bad)
        end
    end
end
