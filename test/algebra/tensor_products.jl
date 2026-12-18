# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: tensor products of complexes, morphisms, reductions and equivalences, and the Kunneth helpers.
using Test
using Random
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, elimination_reduction, minimal_reduction, build_equivalence, reduction_failures, equivalence_failures,
    generator_count, check_dd, homology_group, tensor_product, TensorGenerator, tensor_group, tor_group, kunneth, trivial_reduction, is_trivial_reduction, compose, apply_to_generator,
    interner, generator, identity_morphism, zero_morphism, is_identity_morphism, is_zero_morphism, term_combination, add_combinations, negate_combination, DegreeTruncationError
include("helpers.jl")

"A random complex with its expected homology: (complex, top, expected H_0..H_top)."
function tp_random_complex(rng, top)
    xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
    diags = [Int[rand(rng, [1, 1, 2, 3, 4]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
    dims, mats, expected = random_complex_data(rng, xs, ys, diags; nops = 6)
    return complex_from_matrices(dims, mats), top, expected
end

"A random morphism of degree `degree` of C into itself, matrices with entries in -1:1 on the degrees 0..top."
function tp_random_endo(rng, C, top, degree; name = "m")
    mats = Dict{Int,Matrix{Int}}(n => rand(rng, -1:1, generator_count(C, n + degree), generator_count(C, n)) for n in 0:top if n + degree >= 0)
    return matrix_morphism(C, C, degree, mats; name = name)
end

@testset "tensor products" begin
    @testset "Kunneth helpers" begin
        Z, Z2, Z3, Z4, Z6 = AbelianGroup(1, Int[]), AbelianGroup(0, [2]), AbelianGroup(0, [3]), AbelianGroup(0, [4]), AbelianGroup(0, [6])
        O = AbelianGroup(0, Int[])
        @test tensor_group(Z, Z) == Z && tensor_group(Z2, Z3) == O && tensor_group(Z2, Z2) == Z2 && tensor_group(Z4, Z6) == Z2
        @test tensor_group(AbelianGroup(2, [2]), AbelianGroup(1, [4])) == AbelianGroup(2, [2, 2, 4, 4])      # Z^2 (x) Z, Z^2 (x) Z/4 twice, Z/2 (x) Z, Z/2 (x) Z/4
        @test tor_group(Z, Z2) == O && tor_group(Z4, Z6) == Z2 && tor_group(Z2, Z3) == O && tor_group(Z4, Z4) == Z4
        # S^2 x S^3: H = Z in degrees 0, 2, 3, 5
        S2 = [Z, O, Z]; S3 = [Z, O, O, Z]
        @test [kunneth(S2, S3, n) for n in 0:6] == [Z, O, Z, Z, O, Z, O]
        # P^2(Z/2) x P^2: H_1 = Z/2, H_2 = Z/2 (Tor), H_3 = Z/2 (Tor)
        M2 = [Z, Z2]
        @test [kunneth(M2, M2, n) for n in 0:4] == [Z, AbelianGroup(0, [2, 2]), Z2, Z2, O]
    end

    @testset "the generators and the differential" begin
        rng = Xoshiro(71)
        for t in 1:10
            C1, t1, _ = tp_random_complex(rng, rand(rng, 1:3)); C2, t2, _ = tp_random_complex(rng, rand(rng, 1:3))
            T = tensor_product(C1, C2)
            @test [generator_count(T, n) for n in 0:t1 + t2 + 1] == [sum(generator_count(C1, p) * generator_count(C2, n - p) for p in 0:n) for n in 0:t1 + t2 + 1]
            @test check_dd(T, t1 + t2 + 1)
            # the basis order: (p, a, b) lexicographic, a outer, b inner
            for n in 0:min(3, t1 + t2)
                b = Teocalli.basis(T.graded_module, n)
                @test issorted(b; lt = Teocalli.tensor_product_lt) && length(unique(b)) == length(b)
            end
        end
        # the differential on a generator, by hand: d(a (x) b) = da (x) b + (-1)^|a| a (x) db
        C = complex_from_matrices([1, 2, 1], [[1 -1], reshape([1, 1], 2, 1)])   # d1 = [1 -1], d2 = [1; 1]
        @test check_dd(C, 2)
        T = tensor_product(C, C)
        I = interner(T.graded_module, 3)
        for id in 1:generator_count(T, 3)
            g = generator(I, id)
            p = Int(g.p)
            expect = Dict{TensorGenerator,Int}()
            if p >= 1
                for (j, k) in Teocalli.terms(Teocalli.differential_of_generator(C, p, g.g1))
                    key = TensorGenerator(p - 1, j, g.g2); expect[key] = get(expect, key, 0) + k
                end
            end
            if 3 - p >= 1
                for (j, k) in Teocalli.terms(Teocalli.differential_of_generator(C, 3 - p, g.g2))
                    key = TensorGenerator(p, g.g1, j); expect[key] = get(expect, key, 0) + (iseven(p) ? k : -k)
                end
            end
            got = Dict(generator(interner(T.graded_module, 2), i) => k for (i, k) in Teocalli.terms(Teocalli.differential_of_generator(T, 3, id)))
            @test got == filter(kv -> kv[2] != 0, expect)
        end
    end

    @testset "homology of the tensor product is the Kunneth formula" begin
        rng = Xoshiro(73)
        for t in 1:12
            C1, t1, e1 = tp_random_complex(rng, rand(rng, 1:3)); C2, t2, e2 = tp_random_complex(rng, rand(rng, 1:3))
            T = tensor_product(C1, C2)
            @test [homology_group(T, n) for n in 0:t1 + t2] == [kunneth(e1, e2, n) for n in 0:t1 + t2]
        end
    end

    @testset "morphisms: the Koszul sign and the shortcuts" begin
        rng = Xoshiro(79)
        for t in 1:8
            C1, t1, _ = tp_random_complex(rng, rand(rng, 1:2)); C2, t2, _ = tp_random_complex(rng, rand(rng, 1:2))
            S = tensor_product(C1, C2)
            top = t1 + t2
            for (df, dg, dfp, dgp) in [(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 1, 1), (1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, 0)]
                f = tp_random_endo(rng, C1, t1, df); g = tp_random_endo(rng, C2, t2, dg)
                fp = tp_random_endo(rng, C1, t1, dfp); gp = tp_random_endo(rng, C2, t2, dgp)
                F = tensor_product(f, g; source = S, target = S); Fp = tensor_product(fp, gp; source = S, target = S)
                lhs = compose(F, Fp)
                rhs = tensor_product(compose(f, fp), compose(g, gp); source = S, target = S)
                sgn = isodd(dg * dfp) ? -1 : 1
                @test lhs.degree == rhs.degree == df + dg + dfp + dgp
                for n in 0:top - 1, id in 1:generator_count(S, n)
                    a = Teocalli.apply_to_generator(lhs, n, id); b = Teocalli.apply_to_generator(rhs, n, id)
                    @test a == (sgn == 1 ? b : negate_combination(b))
                end
            end
        end
        C1, _, _ = tp_random_complex(rng, 2); C2, _, _ = tp_random_complex(rng, 2)
        S = tensor_product(C1, C2)
        @test is_identity_morphism(tensor_product(identity_morphism(C1), identity_morphism(C2); source = S, target = S))
        @test is_zero_morphism(tensor_product(zero_morphism(C1, C1; degree = 1), identity_morphism(C2); source = S, target = S))
        @test tensor_product(zero_morphism(C1, C1; degree = 1), identity_morphism(C2); source = S, target = S).degree == 1
        # the differential of C1 (x) C2 is d1 (x) 1 + 1 (x) d2 (with the sign), checked on all generators
        d1 = Teocalli.differential(C1); d2 = Teocalli.differential(C2)
        D = Teocalli.morphism_add(tensor_product(d1, identity_morphism(C2); source = S, target = S), tensor_product(identity_morphism(C1), d2; source = S, target = S))
        for n in 1:3, id in 1:generator_count(S, n)
            @test Teocalli.apply_to_generator(D, n, id) == Teocalli.differential_of_generator(S, n, id)
        end
    end

    @testset "reductions and equivalences" begin
        rng = Xoshiro(83)
        for t in 1:12
            C1, t1, e1 = tp_random_complex(rng, rand(rng, 1:2)); C2, t2, e2 = tp_random_complex(rng, rand(rng, 1:2))
            ρ1 = random_reduction_onto(rng, C1, t1); ρ2 = random_reduction_onto(rng, C2, t2)
            ρ = tensor_product(ρ1, ρ2)
            top = t1 + t2
            @test check_dd(ρ.top_complex, top) && check_dd(ρ.bottom_complex, top)
            @test isempty(reduction_failures(ρ, 0:top + 1))
            # with a trivial factor
            for (a, b) in [(trivial_reduction(C1), ρ2), (ρ1, trivial_reduction(C2))]
                @test isempty(reduction_failures(tensor_product(a, b), 0:top + 1))
            end
        end
        for t in 1:6
            C1, t1, _ = tp_random_complex(rng, rand(rng, 1:2)); C2, t2, _ = tp_random_complex(rng, rand(rng, 1:2))
            @test is_trivial_reduction(tensor_product(trivial_reduction(C1), trivial_reduction(C2)))
            @test isempty(reduction_failures(tensor_product(trivial_reduction(C1), trivial_reduction(C2)), 0:t1 + t2 + 1))
        end
        for t in 1:8
            T1, t1, e1 = tp_random_complex(rng, rand(rng, 1:2)); T2, t2, e2 = tp_random_complex(rng, rand(rng, 1:2))
            E1 = build_equivalence(elimination_reduction(T1, t1), minimal_reduction(T1, t1))
            E2 = build_equivalence(elimination_reduction(T2, t2), minimal_reduction(T2, t2))
            E = tensor_product(E1, E2)
            top = t1 + t2
            @test isempty(equivalence_failures(E, 0:top + 1))
            @test [homology_group(E.right_complex, n) for n in 0:top] == [kunneth(e1, e2, n) for n in 0:top]
            @test [homology_group(E.left_complex, n) for n in 0:top] == [kunneth(e1, e2, n) for n in 0:top]
        end
    end

    @testset "degrees and guards" begin
        rng = Xoshiro(89)
        C1, _, _ = tp_random_complex(rng, 2); C2, _, _ = tp_random_complex(rng, 2)
        T = tensor_product(Teocalli.truncate_degree(C1, 3), C2)
        @test T.maxdeg == 3
        @test_throws DegreeTruncationError generator_count(T, 4)
        # a factor with generators in degree -1 (a bicone) is allowed: the tensor product has mindeg -1, the generators of all pairs, d^2 = 0
        M = Teocalli.graded_module(Int; basis = n -> (n in -1:1 ? [1] : Int[]), mindeg = -1, name = "m")
        Cb = Teocalli.chain_complex(M, (n, g) -> n == 0 ? [(1, 1)] : Tuple{Int,Int}[])
        T2 = tensor_product(Cb, C2)
        @test T2.graded_module.mindeg == -1 && generator_count(T2, -1) == generator_count(C2, 0) && generator_count(T2, 0) == generator_count(C2, 0) + generator_count(C2, 1)
        # a graded module with generators above the base is refused
        Mp = Teocalli.graded_module(Int; basis = n -> (n in 1:2 ? [1] : Int[]), mindeg = 1, name = "mp")
        @test_throws ArgumentError tensor_product(Teocalli.chain_complex(Mp, (n, g) -> Tuple{Int,Int}[]), C2)
    end
end
