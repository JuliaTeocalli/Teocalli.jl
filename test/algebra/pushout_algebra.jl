# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: direct sums, the unreduced suspension, cone2 and the reduction built from a sequence A -i-> B -j-> C with
# retraction rho of i and section sigma of j (cone_quotient_reduction).
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, minimal_reduction, elimination_reduction, equivalence_of, build_equivalence, reduction_failures, equivalence_failures, dmatrix, generator_count, check_dd, apply, apply_to_generator,
    homology_group, AbelianGroup, direct_sum, direct_sum_morphism, direct_sum_equivalence, DirectSumGenerator, suspension2_complex, suspension2_reduction, suspension2_equivalence, cone, cone2,
    cone2_equivalence, cone_equivalence, cone_quotient_reduction, identity_morphism, zero_morphism, build_morphism, term_combination, zero_combination, differential_of_generator, differential_of_combination, make_combination, basis, interner, intern!, generator, compose,
    ConeGenerator, trivial_reduction
include("helpers.jl")

function pa_random_complex(rng, top)
    xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
    diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
    dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
    return complex_from_matrices(dims, mats)
end

# a chain map C -> C that is a multiple of the identity plus a null-homotopic one (as in test/algebra/cones.jl)
function pa_chain_map(rng, C, top, k)
    d(n) = (n >= 1 && n <= top) ? Matrix(dmatrix(C, n)) : zeros(Int, generator_count(C, n - 1), generator_count(C, n))
    S = Dict(n => rand(rng, -1:1, generator_count(C, n + 1), generator_count(C, n)) for n in 0:top)
    s(n) = n in 0:top ? S[n] : zeros(Int, generator_count(C, n + 1), generator_count(C, n))
    mats = Dict{Int,Matrix{Int}}()
    for n in 0:top
        M = k * eyeint(generator_count(C, n))
        n + 1 <= top && (M += d(n + 1) * s(n))
        n >= 1 && (M += s(n - 1) * d(n))
        mats[n] = M
    end
    return matrix_morphism(C, C, 0, mats; name = "φ")
end

@time @testset "pushout algebra" begin
    @testset "direct sums" begin
        rng = Xoshiro(21)
        for t in 1:15
            top = rand(rng, 1:3)
            C1 = pa_random_complex(rng, top); C2 = pa_random_complex(rng, top)
            S = direct_sum(C1, C2)
            @test [generator_count(S, n) for n in 0:top] == [generator_count(C1, n) + generator_count(C2, n) for n in 0:top]
            @test check_dd(S, top)
            for n in 0:top
                @test homology_group(S, n) == Teocalli.direct_sum([homology_group(C1, n), homology_group(C2, n)])
            end
            E1 = equivalence_of(minimal_reduction(C1, top)); E2 = build_equivalence(elimination_reduction(C2, top), minimal_reduction(C2, top))
            E = direct_sum_equivalence(E1, E2)
            @test isempty(equivalence_failures(E, 0:top))
            @test all(n -> homology_group(E.right_complex, n) == homology_group(S, n), 0:top)
        end
    end

    @testset "the unreduced suspension" begin
        rng = Xoshiro(23)
        for t in 1:15
            top = rand(rng, 1:4)
            C = pa_random_complex(rng, top)
            S = suspension2_complex(C)
            @test [generator_count(S, n) for n in 0:top + 1] == [0; [generator_count(C, n) for n in 0:top]]
            @test check_dd(S, top + 1)
            for n in 1:top + 1
                @test homology_group(S, n) == homology_group(C, n - 1)
            end
            ρ = minimal_reduction(C, top)
            R = suspension2_reduction(ρ)
            @test isempty(reduction_failures(R, 0:top + 1))
            E = suspension2_equivalence(build_equivalence(elimination_reduction(C, top), ρ))
            @test isempty(equivalence_failures(E, 0:top + 1))
        end
    end

    @testset "cone2 is the cone regraded" begin
        rng = Xoshiro(25)
        for t in 1:12
            top = rand(rng, 1:3)
            C = pa_random_complex(rng, top)
            φ = pa_chain_map(rng, C, top, rand(rng, -2:2))
            c = cone(φ); c2 = cone2(φ)
            @test [generator_count(c2, n) for n in -1:top - 1] == [generator_count(c, n + 1) for n in -1:top - 1]
            for n in 0:top - 1
                @test dmatrix(c2, n) == dmatrix(c, n + 1)
            end
            # the equivalence of the cone of phi from those of C (the left bottoms are C itself; a trivial and a non-trivial left reduction)
            E0 = equivalence_of(minimal_reduction(C, top)); E1 = build_equivalence(elimination_reduction(C, top), minimal_reduction(C, top))
            Ec = cone2_equivalence(φ, E0, equivalence_of(minimal_reduction(C, top)); cone = c2)
            @test isempty(equivalence_failures(Ec, 0:top - 2))
            @test all(n -> homology_group(Ec.right_complex, n) == homology_group(c2, n), 0:top - 2)
        end
    end

    @testset "the cone quotient reduction on a direct sum" begin
        rng = Xoshiro(27)
        for t in 1:10
            top = rand(rng, 1:3)
            A = pa_random_complex(rng, top); C = pa_random_complex(rng, top)
            B = direct_sum(A, C)
            i = build_morphism(A, B, 0, (n, id) -> term_combination(n, intern!(interner(B, n), DirectSumGenerator(Int8(0), Int32(id)))); strategy = :generator, name = "i")
            ρ = build_morphism(B, A, 0, (n, id) -> (g = generator(interner(B, n), id); g.tag == 0 ? term_combination(n, g.id) : zero_combination(n)); strategy = :generator, name = "rho")
            j = build_morphism(B, C, 0, (n, id) -> (g = generator(interner(B, n), id); g.tag == 1 ? term_combination(n, g.id) : zero_combination(n)); strategy = :generator, name = "j")
            σ = build_morphism(C, B, 0, (n, id) -> term_combination(n, intern!(interner(B, n), DirectSumGenerator(Int8(1), Int32(id)))); strategy = :generator, name = "sigma")
            R = cone_quotient_reduction(A, i, ρ, B, j, σ, C)
            @test isempty(reduction_failures(R, 0:top - 1))
            @test all(n -> homology_group(R.top_complex, n) == homology_group(C, n), 0:top - 1)
        end
    end
end
