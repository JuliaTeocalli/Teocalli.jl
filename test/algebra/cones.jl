# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: cones, the effective homology of a cone, and its agreement with the basic perturbation lemma.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, simplicial_chain_complex, elimination_reduction, minimal_reduction, equivalence_of, build_equivalence,
    reduction_failures, equivalence_failures, dmatrix, generator_count, check_dd, build_morphism, term_combination, zero_combination, apply, build_reduction, zero_morphism,
    identity_morphism, compose, n_morphism, cone, cone_equivalence, cone_diagonal_morphism, cone_triangle_morphism, ConeGenerator, basic_perturbation, homology_group,
    graded_module, chain_complex, interner, generator, intern!, basis, generator_terms, differential_of_generator, f_vector, ConeGenerator, cone_graded_module
include("helpers.jl")

subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in subsets(v - 1, k - 1)]
rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]

# the chain map k + d s + s d on a complex with generators in degrees 0..top (s of degree +1 with entries in -1..1)
function null_homotopic_plus(rng, C, top, k)
    d(n) = (n >= 1 && n <= top) ? Matrix(dmatrix(C, n)) : zeros(Int, generator_count(C, n - 1), generator_count(C, n))
    S = Dict(n => rand(rng, -1:1, generator_count(C, n + 1), generator_count(C, n)) for n in 0:top)       # s_n: C_n -> C_{n+1}
    s(n) = n in 0:top ? S[n] : zeros(Int, generator_count(C, n + 1), generator_count(C, n))
    mats = Dict{Int,Matrix{Int}}()
    for n in 0:top
        m = generator_count(C, n)
        M = k * eyeint(m)
        n + 1 <= top && (M += d(n + 1) * s(n))
        n >= 1 && (M += s(n - 1) * d(n))
        mats[n] = M
    end
    return matrix_morphism(C, C, 0, mats; name = "φ")
end

function chain_map_failures(φ, top)
    C0, C1 = φ.target, φ.source
    for n in 1:top
        morphism_matrix(φ, n - 1) * Matrix(dmatrix(C1, n)) == Matrix(dmatrix(C0, n)) * morphism_matrix(φ, n) || return false
    end
    return true
end

@time @testset "cones" begin
    @testset "cone of a chain map" begin
        rng = Xoshiro(41)
        for t in 1:20
            top = rand(rng, 1:3)
            xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
            diags = [Int[rand(rng, [1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
            C = complex_from_matrices(dims, mats)
            φ = null_homotopic_plus(rng, C, top, rand(rng, -2:2))
            @test chain_map_failures(φ, top)
            c = cone(φ)
            @test check_dd(c, top + 1)
            @test [generator_count(c, n) for n in 0:top + 1] == [generator_count(C, n) + (n >= 1 ? generator_count(C, n - 1) : 0) for n in 0:top + 1]
            # d(con1 y) = con0 φ y - con1 d y
            for n in 1:top + 1, y in 1:generator_count(C, n - 1)
                i = findfirst(==(ConeGenerator(Int8(1), Int32(y))), basis(c, n))
                got = Dict(generator_terms(c, differential_of_generator(c, n, i)))
                want = Dict{ConeGenerator,Int}()
                for (j, v) in Teocalli.terms(apply(φ, term_combination(n - 1, y))); want[ConeGenerator(Int8(0), j)] = v; end
                for (j, v) in Teocalli.terms(Teocalli.differential_of_generator(C, n - 1, y)); want[ConeGenerator(Int8(1), j)] = -v; end
                @test got == want
            end
        end
        @test_throws ArgumentError cone(zero_morphism(complex_from_matrices([1], Matrix{Int}[]), complex_from_matrices([1], Matrix{Int}[]); degree = 1))
    end

    @testset "the cone of the identity is acyclic" begin
        for facets in ([[1, 2], [2, 3], [1, 3]], rp2)
            C = simplicial_chain_complex(facets)
            top = length(f_vector(C)) - 1
            c = cone(identity_morphism(C))
            @test all(n -> homology_group(c, n) == AbelianGroup(0, Int[]), 0:top + 1)
        end
    end

    @testset "the cone equivalence on random chain maps" begin
        rng = Xoshiro(43)
        for t in 1:15
            top = rand(rng, 1:3)
            xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
            diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
            T = complex_from_matrices(dims, mats)
            ρL = elimination_reduction(T, top)
            C = ρL.bottom_complex
            E0 = build_equivalence(ρL, minimal_reduction(T, top))         # C <= T => M, a non-trivial left reduction
            E1 = equivalence_of(minimal_reduction(C, top))                # C <= C => M'
            φ = null_homotopic_plus(rng, C, top, rand(rng, -2:2))
            c = cone(φ)
            E = cone_equivalence(φ, E0, E1; cone = c)
            @test E.left_complex === c
            @test isempty(equivalence_failures(E, 0:top + 1))
            @test check_dd(E.top_complex, top + 1) && check_dd(E.right_complex, top + 1)
            @test all(n -> homology_group(E.right_complex, n) == homology_group(c, n), 0:top + 1)
        end
    end

    @testset "the cone equivalence is the basic perturbation lemma applied to the cone of the zero morphism" begin
        rng = Xoshiro(47)
        for t in 1:10
            top = rand(rng, 1:3)
            xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
            diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
            dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
            T = complex_from_matrices(dims, mats)
            ρL = elimination_reduction(T, top)
            C = ρL.bottom_complex
            E0 = build_equivalence(ρL, minimal_reduction(T, top)); E1 = equivalence_of(minimal_reduction(C, top))
            φ = null_homotopic_plus(rng, C, top, rand(rng, -2:2))
            E = cone_equivalence(φ, E0, E1; cone = cone(φ))
            lf1, lg0 = E1.left_reduction.f, E0.left_reduction.g
            hphi = compose(lg0, compose(φ, lf1))
            rf0, rg0, rh0, rf1, rg1, rh1 = E0.right_reduction.f, E0.right_reduction.g, E0.right_reduction.h, E1.right_reduction.f, E1.right_reduction.g, E1.right_reduction.h
            T0, T1, M0, M1 = E0.top_complex, E1.top_complex, E0.right_complex, E1.right_complex
            hc0 = cone(zero_morphism(T1, T0); M = E.top_complex.graded_module); ec0 = cone(zero_morphism(M1, M0); M = E.right_complex.graded_module)
            ρ0 = build_reduction(hc0, ec0, cone_diagonal_morphism(hc0, ec0, rf0, rf1), cone_diagonal_morphism(ec0, hc0, rg0, rg1),
                            cone_diagonal_morphism(hc0, hc0, rh0, n_morphism(-1, rh1)))
            @test isempty(reduction_failures(ρ0, 0:top + 1))
            δ = cone_triangle_morphism(hc0, hc0, zero_morphism(T0, T0; degree = -1), zero_morphism(T1, T1; degree = -1), hphi)
            ρ1, δB = basic_perturbation(ρ0, δ)
            R = E.right_reduction
            for n in 0:top + 1
                @test morphism_matrix(ρ1.f, n) == morphism_matrix(R.f, n)
                @test morphism_matrix(ρ1.g, n) == morphism_matrix(R.g, n)
                @test morphism_matrix(ρ1.h, n) == morphism_matrix(R.h, n)
                n >= 1 && @test Matrix(dmatrix(ρ1.top_complex, n)) == Matrix(dmatrix(E.top_complex, n))
                n >= 1 && @test Matrix(dmatrix(ρ1.bottom_complex, n)) == Matrix(dmatrix(E.right_complex, n))
            end
        end
    end

    @testset "concrete case: RP^2 and a circle, H(cone of the inclusion) = H(X, A)" begin
        X = simplicial_chain_complex(rp2; name = "RP2")
        A = simplicial_chain_complex([[1, 2], [2, 3], [1, 3]]; name = "circle")
        # simplices are tuples padded with -1 to the dimension of the complex plus one: pad those of the circle to the length 3 of RP^2
        pad(g) = ntuple(j -> j <= length(g) ? g[j] : Int32(-1), 3)
        inc = build_morphism(A, X, 0, (n, id) -> term_combination(n, intern!(interner(X.graded_module, n), pad(generator(interner(A.graded_module, n), id)))); strategy = :generator, name = "incl")
        @test chain_map_failures(inc, 1)
        # relative chains X/A, built independently: the simplices of X outside A, boundary terms in A dropped
        inA(n, g) = g in map(pad, basis(A, n))
        M = graded_module(eltype(basis(X, 0)); basis = n -> [g for g in basis(X, n) if !inA(n, g)], name = "X/A")
        Q = chain_complex(M, (n, g) -> [(h, k) for (h, k) in generator_terms(X, differential_of_generator(X, n, intern!(interner(X.graded_module, n), g))) if !inA(n - 1, h)]; name = "X/A")
        c = cone(inc)
        E = cone_equivalence(inc, equivalence_of(minimal_reduction(X, 2)), equivalence_of(minimal_reduction(A, 1)); cone = c)
        @test isempty(equivalence_failures(E, 0:3))
        @test check_dd(Q, 2) && check_dd(c, 3) && check_dd(E.right_complex, 3)
        for n in 0:3
            @test homology_group(c, n) == homology_group(Q, n) == homology_group(E.right_complex, n)
        end
        @test sum(generator_count(E.right_complex, n) for n in 0:3) < sum(generator_count(c, n) for n in 0:3)         # the effective model is smaller
    end
end
