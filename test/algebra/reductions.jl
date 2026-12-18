# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: reductions, equivalences, composition, perturbed complexes.
using Test
using Teocalli
using Teocalli: Combination, zero_combination, term_combination, complex_from_matrices, build_morphism, apply, zero_morphism, identity_morphism, compose, morphism_add,
    build_reduction, trivial_reduction, build_equivalence, equivalence_of, trivial_equivalence, perturbed, reduction_failures, equivalence_failures,
    morphism_differences, check_dd, dmatrix, Reduction, Equivalence

# the contractible pair: T = {b in deg 1, a, p in deg 0}, d b = a, onto B = {p}
function pair_reduction()
    T = complex_from_matrices([2, 1], [reshape([1, 0], 2, 1)]; name = "T")
    B = complex_from_matrices([1], Matrix{Int}[]; name = "B")
    f = build_morphism(T, B, 0, (n, id) -> n == 0 ? (id == 2 ? term_combination(0, 1) : zero_combination(0)) : zero_combination(n); name = "f")
    g = build_morphism(B, T, 0, (n, id) -> n == 0 ? term_combination(0, 2) : zero_combination(n); name = "g")
    h = build_morphism(T, T, 1, (n, id) -> n == 0 && id == 1 ? term_combination(1, 1) : zero_combination(n + 1); name = "h")
    return build_reduction(T, B, f, g, h; name = "pair")
end

# T2 = T plus a second pair (b2, a2), onto T
function second_pair_reduction(T)
    T2 = complex_from_matrices([3, 2], [[1 0; 0 0; 0 1]]; name = "T2")
    f = build_morphism(T2, T, 0, (n, id) -> n == 0 ? (id <= 2 ? term_combination(0, id) : zero_combination(0)) : (id == 1 ? term_combination(1, 1) : zero_combination(1)); name = "f2")
    g = build_morphism(T, T2, 0, (n, id) -> term_combination(n, id); name = "g2")
    h = build_morphism(T2, T2, 1, (n, id) -> n == 0 && id == 3 ? term_combination(1, 2) : zero_combination(n + 1); name = "h2")
    return build_reduction(T2, T, f, g, h; name = "pair2")
end

const ALL_IDS = ["fg", "gf+dh+hd", "hh", "fh", "hg", "df=fd", "dg=gd"]
has(bad, id) = any(m -> startswith(m, id * ":"), bad)

@testset "reductions" begin
    @testset "trivial and hand-made" begin
        C = complex_from_matrices([2, 1], [reshape([1, 0], 2, 1)])
        @test isempty(reduction_failures(trivial_reduction(C), 0:1))
        ρ = pair_reduction()
        @test isempty(reduction_failures(ρ, 0:1))
        ρ2 = second_pair_reduction(ρ.top_complex)
        @test isempty(reduction_failures(ρ2, 0:1))
    end

    @testset "composition" begin
        ρ = pair_reduction()
        ρ2 = second_pair_reduction(ρ.top_complex)
        c = compose(ρ, ρ2)
        @test c.top_complex === ρ2.top_complex && c.bottom_complex === ρ.bottom_complex
        @test isempty(reduction_failures(c, 0:1))
        @test compose(trivial_reduction(ρ.top_complex), ρ2) === ρ2 && compose(ρ, trivial_reduction(ρ.top_complex)) === ρ
        @test_throws ArgumentError compose(ρ2, ρ)
        # h = th + tg bh tf on a generator: a2 (id 3, degree 0) goes to b2 by th, and a (id 1) to b by tg bh tf
        @test apply(c.h, term_combination(0, 3)) == term_combination(1, 2)
        @test apply(c.h, term_combination(0, 1)) == term_combination(1, 1)
    end

    @testset "each identity is reported" begin
        C3 = complex_from_matrices([1, 1, 1], [zeros(Int, 1, 1), zeros(Int, 1, 1)])
        up(n, id) = term_combination(n + 1, 1)
        hbad = build_morphism(C3, C3, 1, up; name = "hbad")
        r = build_reduction(C3, C3, identity_morphism(C3), identity_morphism(C3), hbad)
        bad = reduction_failures(r, 0:0)
        @test has(bad, "hh")
        zf = zero_morphism(C3, C3)
        @test has(reduction_failures(build_reduction(C3, C3, zf, identity_morphism(C3), zero_morphism(C3, C3; degree = 1)), 0:1), "fg")

        C2 = complex_from_matrices([1, 1], [ones(Int, 1, 1)])      # d x1 = x0
        z1 = zero_morphism(C2, C2; degree = 1)
        h0 = build_morphism(C2, C2, 1, (n, id) -> n == 0 ? term_combination(1, 1) : zero_combination(n + 1); name = "h0")
        @test has(reduction_failures(build_reduction(C2, C2, identity_morphism(C2), identity_morphism(C2), h0), 0:0), "gf+dh+hd")
        fcut = build_morphism(C2, C2, 0, (n, id) -> n == 0 ? term_combination(0, id) : zero_combination(n); name = "fcut")     # kills degree 1
        @test has(reduction_failures(build_reduction(C2, C2, fcut, identity_morphism(C2), z1), 0:1), "df=fd")
        gcut = build_morphism(C2, C2, 0, (n, id) -> n == 0 ? term_combination(0, id) : zero_combination(n); name = "gcut")
        @test has(reduction_failures(build_reduction(C2, C2, identity_morphism(C2), gcut, z1), 0:1), "dg=gd")

        # fh and hg: a reduction with a degree-1 cycle e on both sides, h sent into the cycle
        T = complex_from_matrices([2, 2], [[1 0; 0 0]]; name = "Te")      # d b = a, d e = 0
        B = complex_from_matrices([1, 1], [zeros(Int, 1, 1)]; name = "Be")
        f = build_morphism(T, B, 0, (n, id) -> n == 0 ? (id == 2 ? term_combination(0, 1) : zero_combination(0)) : (id == 2 ? term_combination(1, 1) : zero_combination(1)); name = "f")
        g = build_morphism(B, T, 0, (n, id) -> n == 0 ? term_combination(0, 2) : term_combination(1, 2); name = "g")
        hgood = build_morphism(T, T, 1, (n, id) -> n == 0 && id == 1 ? term_combination(1, 1) : zero_combination(n + 1); name = "h")
        @test isempty(reduction_failures(build_reduction(T, B, f, g, hgood), 0:1))
        hfh = build_morphism(T, T, 1, (n, id) -> n == 0 && id == 1 ? Combination(1, Int32[1, 2], [1, 1]) : zero_combination(n + 1); name = "hfh")
        @test has(reduction_failures(build_reduction(T, B, f, g, hfh), 0:1), "fh")
        hhg = build_morphism(T, T, 1, (n, id) -> n == 0 ? (id == 1 ? term_combination(1, 1) : term_combination(1, 2)) : zero_combination(n + 1); name = "hhg")
        @test has(reduction_failures(build_reduction(T, B, f, g, hhg), 0:1), "hg")
    end

    @testset "shapes are checked" begin
        ρ = pair_reduction()
        @test_throws ArgumentError build_reduction(ρ.top_complex, ρ.bottom_complex, ρ.g, ρ.g, ρ.h)
        @test_throws ArgumentError build_reduction(ρ.top_complex, ρ.bottom_complex, ρ.f, ρ.g, zero_morphism(ρ.top_complex, ρ.top_complex))
    end

    @testset "equivalences" begin
        ρ = pair_reduction()
        E = equivalence_of(ρ)
        @test E.left_complex === ρ.top_complex && E.right_complex === ρ.bottom_complex && isempty(equivalence_failures(E, 0:1))
        T = trivial_equivalence(ρ.top_complex)
        @test isempty(equivalence_failures(T, 0:1))
        @test_throws ArgumentError build_equivalence(ρ, trivial_reduction(ρ.bottom_complex))
    end

    @testset "perturbed complex" begin
        C = complex_from_matrices([2, 2, 1], [[1 0; 0 0], reshape([0, 0], 2, 1)])
        δ = build_morphism(C, C, -1, (n, id) -> n == 2 ? term_combination(1, 2) : (n == 1 && id == 2 ? term_combination(0, 2) : zero_combination(n - 1)); name = "δ")
        P = perturbed(C, δ)
        @test P.graded_module === C.graded_module
        @test Matrix(dmatrix(P, 1)) == [1 0; 0 1] && Matrix(dmatrix(P, 2)) == reshape([0, 1], 2, 1)
        @test_throws ErrorException check_dd(P, 2)      # (d1 + δ1)(d2 + δ2) = (0, 1)^T != 0: this δ does not give a complex
        @test_throws ArgumentError perturbed(C, zero_morphism(C, C))
    end
end
