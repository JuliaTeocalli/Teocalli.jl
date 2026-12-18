# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the basic and easy perturbation lemmas.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, elimination_reduction, reduction_failures, equivalence_failures, dmatrix, generator_count, check_dd,
    build_morphism, term_combination, zero_combination, apply, build_reduction, trivial_reduction, equivalence_of, perturbed, bpl_sigma, basic_perturbation,
    easy_perturbation, perturb, special_bpl, special_bpl_2, PerturbationSeriesError, zero_morphism, identity_morphism, is_zero_morphism, Combination
include("helpers.jl")

# the identities of a reduction on degrees 0:N, and d'^2 = 0 on both new complexes
function check_perturbed(ρ, N)
    @test isempty(reduction_failures(ρ, 0:N))
    @test check_dd(ρ.top_complex, N) && check_dd(ρ.bottom_complex, N)
end

function leveled_case(rng)
    nlev = rand(rng, 2:4); top = rand(rng, 1:3)
    dims, mats, levels = random_leveled_complex(rng, nlev, top)
    C = complex_from_matrices(dims, mats; name = "lev")
    return C, elimination_reduction(C, top), mats, levels, nlev, top
end

@testset "perturbation lemmas" begin
    @testset "basic lemma on random filtered complexes" begin
        rng = Xoshiro(23)
        for t in 1:40
            C, ρ, mats, levels, nlev, top = leveled_case(rng)
            dels = random_lowering_perturbation(rng, mats, levels, nlev)
            δ = matrix_morphism(C, C, -1, Dict(n => dels[n] for n in 1:top); name = "δ")
            @test isempty(reduction_failures(ρ, 0:top))
            ρ2, δB = basic_perturbation(ρ, δ; maxiter = nlev - 1)         # at most nlev non-zero terms: the bound is enough
            check_perturbed(ρ2, top)
            @test ρ2.top_complex.graded_module === C.graded_module && ρ2.bottom_complex.graded_module === ρ.bottom_complex.graded_module
            @test all(n -> Matrix(dmatrix(ρ2.top_complex, n)) == mats[n] + dels[n], 1:top)                                  # top: d + δ
            @test all(n -> Matrix(dmatrix(ρ2.bottom_complex, n)) == Matrix(dmatrix(ρ.bottom_complex, n)) + morphism_matrix(δB, n), 1:top)       # bottom: d_B + f δ σ g
        end
    end

    @testset "easy lemma on random filtered complexes" begin
        rng = Xoshiro(29)
        for t in 1:40
            C, ρ, mats, levels, nlev, top = leveled_case(rng)
            kept = ρ.origin[2]
            lev_small = [levels[n + 1][kept[n + 1]] for n in 0:top]
            dB = [Matrix(dmatrix(ρ.bottom_complex, n)) for n in 1:top]
            dels = random_lowering_perturbation(rng, dB, lev_small, nlev)
            δB = matrix_morphism(ρ.bottom_complex, ρ.bottom_complex, -1, Dict(n => dels[n] for n in 1:top); name = "δB")
            ρ2, δ = easy_perturbation(ρ, δB)
            check_perturbed(ρ2, top)
            @test all(n -> Matrix(dmatrix(ρ2.bottom_complex, n)) == dB[n] + dels[n], 1:top)
            @test all(n -> Matrix(dmatrix(ρ2.top_complex, n)) == mats[n] + morphism_matrix(δ, n), 1:top)                          # top: d + g δ_B f
        end
    end

    @testset "perturbation of an equivalence" begin
        rng = Xoshiro(31)
        for t in 1:15
            C, ρ, mats, levels, nlev, top = leveled_case(rng)
            dels = random_lowering_perturbation(rng, mats, levels, nlev)
            δ = matrix_morphism(C, C, -1, Dict(n => dels[n] for n in 1:top); name = "δ")
            E = equivalence_of(ρ)
            E2 = perturb(E, δ; maxiter = nlev - 1)                     # δ lives on left_complex = C
            @test isempty(equivalence_failures(E2, 0:top))
            @test all(n -> Matrix(dmatrix(E2.left_complex, n)) == mats[n] + dels[n], 1:top)
            @test check_dd(E2.left_complex, top) && check_dd(E2.right_complex, top)
        end
    end

    @testset "zero perturbation, h = 0, no nilpotency" begin
        rng = Xoshiro(37)
        C, ρ, mats, levels, nlev, top = leveled_case(rng)
        ρ0, b0 = basic_perturbation(ρ, zero_morphism(C, C; degree = -1))
        @test ρ0 === ρ && is_zero_morphism(b0)
        # h = 0 (trivial reduction): the result is a reduction onto the perturbed bottom, whose perturbation is δ itself
        dels = random_lowering_perturbation(rng, mats, levels, nlev)
        δ = matrix_morphism(C, C, -1, Dict(n => dels[n] for n in 1:top))
        ρt, bt = basic_perturbation(trivial_reduction(C), δ)
        check_perturbed(ρt, top)
        @test all(n -> morphism_matrix(bt, n) == dels[n], 1:top)
        # not nilpotent: d b = 2 a, δ b = a, h a = b: (-h δ) b = -b, b, -b, ...
        T = complex_from_matrices([2, 1], [reshape([2, 0], 2, 1)]; name = "T")
        B = complex_from_matrices([1], Matrix{Int}[]; name = "B")
        f = build_morphism(T, B, 0, (n, id) -> n == 0 && id == 2 ? term_combination(0, 1) : zero_combination(n); name = "f")
        g = build_morphism(B, T, 0, (n, id) -> term_combination(0, 2); name = "g")
        h = build_morphism(T, T, 1, (n, id) -> n == 0 && id == 1 ? term_combination(1, 1) : zero_combination(n + 1); name = "h")
        ρbad = build_reduction(T, B, f, g, h)
        δbad = matrix_morphism(T, T, -1, Dict(1 => reshape([1, 0], 2, 1)))
        @test_throws PerturbationSeriesError apply(bpl_sigma(h, δbad; maxiter = 50), term_combination(1, 1))
        ρl, _ = basic_perturbation(ρbad, δbad; maxiter = 20)                    # lazy: the series is summed on first use
        @test_throws PerturbationSeriesError apply(ρl.h, term_combination(0, 1))
        @test_throws ArgumentError basic_perturbation(ρbad, matrix_morphism(T, T, 0, Dict{Int,Matrix{Int}}()))     # wrong degree
        @test_throws ArgumentError basic_perturbation(ρbad, matrix_morphism(B, B, -1, Dict{Int,Matrix{Int}}()))    # wrong complex
    end

    @testset "special lemmas and dispatch" begin
        # T: degree 1 {b, e}, degree 0 {a, p}, d b = a; B: {e}, {p}, d = 0; f kills a and b; h a = b
        T = complex_from_matrices([2, 2], [[1 0; 0 0]]; name = "T")
        B = complex_from_matrices([1, 1], [zeros(Int, 1, 1)]; name = "B")
        f = build_morphism(T, B, 0, (n, id) -> n == 0 ? (id == 2 ? term_combination(0, 1) : zero_combination(0)) : (id == 2 ? term_combination(1, 1) : zero_combination(1)); name = "f")
        g = build_morphism(B, T, 0, (n, id) -> n == 0 ? term_combination(0, 2) : term_combination(1, 2); name = "g")
        h = build_morphism(T, T, 1, (n, id) -> n == 0 && id == 1 ? term_combination(1, 1) : zero_combination(n + 1); name = "h")
        ρ = build_reduction(T, B, f, g, h)
        @test isempty(reduction_failures(ρ, 0:1))
        # special_bpl keeps g: needs h δ g = 0 and f δ g = 0. δ b = p: h p = 0, δ g = 0
        δ1 = matrix_morphism(T, T, -1, Dict(1 => [0 0; 1 0]))
        sp = special_bpl(ρ, δ1)
        @test sp.bottom_complex === B && sp.g.source === B
        check_perturbed(sp, 1)
        @test Matrix(dmatrix(sp.top_complex, 1)) == [1 0; 1 0]
        @test all(iszero, morphism_matrix(basic_perturbation(ρ, δ1)[2], 1))               # the bottom perturbation vanishes here
        # special_bpl_2 keeps f: needs f δ σ h = 0. δ e = a: δ h a = δ b = 0
        δ2 = matrix_morphism(T, T, -1, Dict(1 => [0 1; 0 0]))
        sp2 = special_bpl_2(ρ, δ2)
        @test sp2.bottom_complex === B
        check_perturbed(sp2, 1)
        @test Matrix(dmatrix(sp2.top_complex, 1)) == [1 1; 0 0]
        # the basic lemma agrees with both where they apply, and changes nothing at the bottom
        ρb, δB = basic_perturbation(ρ, δ2)
        check_perturbed(ρb, 1)
        @test all(iszero, morphism_matrix(δB, 1))
        @test special_bpl(ρ, zero_morphism(T, T; degree = -1)) === ρ && special_bpl_2(ρ, zero_morphism(T, T; degree = -1)) === ρ
        δ = δ2
        # dispatch: top goes to the basic lemma, bottom to the easy lemma, a shared graded module is ambiguous
        r1, _ = perturb(ρ, δ)
        @test r1.origin[1] === :basic_perturbation_lemma
        δB2 = matrix_morphism(B, B, -1, Dict(1 => reshape([0], 1, 1)))
        @test perturb(ρ, δB2)[1].origin[1] === :easy_perturbation_lemma
        @test_throws ArgumentError perturb(trivial_reduction(T), δ)                 # top and bottom share the graded module
        @test_throws ArgumentError perturb(ρ, matrix_morphism(complex_from_matrices([1], Matrix{Int}[]), complex_from_matrices([1], Matrix{Int}[]), -1, Dict{Int,Matrix{Int}}()))
    end
end
