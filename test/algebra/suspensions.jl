# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: coalgebras and the suspension of chain complexes, morphisms, reductions, equivalences and coalgebras.
using Test
using Random
using SparseArrays
using Teocalli
using Teocalli: complex_from_matrices, minimal_reduction, elimination_reduction, equivalence_of, build_equivalence, reduction_failures, equivalence_failures, dmatrix, generator_count, check_dd,
    suspension_complex, suspension_reduction, suspension_equivalence, suspension_morphism, suspension_coalgebra, coalgebra, coalgebra_failures, tensor_combination, tensor_product,
    SBase, S_BASE_GENERATOR, apply_to_generator, apply, terms, differential_of_generator, interner, generator, identity_morphism, zero_morphism, trivial_reduction, basis, term_combination
include("helpers.jl")

# a complex with one generator in degree 0 and d_1 = 0 (the reduced complexes the suspension is defined on), from the random data of the other tests
function reduced_random_complex(rng, top)
    xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
    diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
    dims, mats, _ = random_complex_data(rng, xs, ys, diags; nops = 8)
    dims = copy(dims); dims[1] = 1
    mats = copy(mats); mats[1] = zeros(Int, 1, dims[2])
    return complex_from_matrices(dims, mats)
end

# the primitive coproduct of a reduced complex: e -> e (x) e, x -> e (x) x + x (x) e (a chain map when d_1 = 0)
function primitive_coalgebra(C)
    T = tensor_product(C, C)
    e = intern_id(C, 0, 1)
    rule = (n, id) -> n == 0 ? tensor_combination(T, 0, [(0, e, e, 1)]) : tensor_combination(T, n, [(0, e, id, 1), (n, id, e, 1)])
    return coalgebra(C, rule; tensor = T, name = "prim($(C.name))")
end
intern_id(C, n, i) = Int32(i)

@testset "is_quotient" begin
    G(r, t...) = Teocalli.AbelianGroup(r, collect(t))
    @test Teocalli.is_quotient(G(1), G(0, 5))             # Z -> Z/5
    @test Teocalli.is_quotient(G(0, 4), G(0, 2))
    @test !Teocalli.is_quotient(G(0, 2, 2), G(0, 4))
    @test Teocalli.is_quotient(G(0, 12), G(0, 3)) && Teocalli.is_quotient(G(0, 12), G(0, 4)) && !Teocalli.is_quotient(G(0, 12), G(0, 24))
    @test !Teocalli.is_quotient(G(0, 12), G(1))
    @test Teocalli.is_quotient(G(2, 3), G(1, 3)) && !Teocalli.is_quotient(G(1), G(2))
    @test Teocalli.is_quotient(G(0), G(0)) && Teocalli.is_quotient(G(0, 6, 6), G(0, 2, 6)) && !Teocalli.is_quotient(G(0, 2), G(0, 2, 2))
    @test Teocalli.is_quotient(G(1, 2), G(0, 2, 2)) && Teocalli.is_quotient(G(2), G(0, 2, 2)) && !Teocalli.is_quotient(G(1), G(0, 2, 2))
    for a in (G(0), G(1), G(0, 2), G(0, 6), G(1, 3), G(0, 2, 4)), b in (G(0), G(1), G(0, 2), G(0, 3), G(0, 4), G(0, 6))
        Teocalli.is_quotient(a, a) || error("is_quotient(a, a) is false for $a")
    end
end

@time @testset "suspensions" begin
    @testset "the suspension of a complex" begin
        rng = Xoshiro(5)
        for t in 1:25
            top = rand(rng, 1:4)
            C = reduced_random_complex(rng, top)
            S = suspension_complex(C)
            @test [generator_count(S, n) for n in 0:top + 1] == [1, 0, [generator_count(C, n - 1) for n in 2:top + 1]...]
            @test check_dd(S, top + 1)
            for n in 3:top + 1
                @test dmatrix(S, n) == dmatrix(C, n - 1)
            end
            @test iszero(dmatrix(S, 2)) && iszero(dmatrix(S, 1))
            @test basis(S, 0) == [S_BASE_GENERATOR]
            @test Teocalli.generator(Teocalli.interner(S, 0), 1) isa SBase
            # twice
            SS = suspension_complex(S)
            @test [generator_count(SS, n) for n in 0:top + 2] == [1, 0, 0, [generator_count(C, n - 2) for n in 3:top + 2]...]
        end
    end

    @testset "a complex that is not reduced is refused" begin
        C = complex_from_matrices([1, 1], [reshape([2], 1, 1)])     # d_1 != 0 (and H_0 = Z/2)
        S = suspension_complex(C)
        @test_throws ArgumentError dmatrix(S, 2)
        C2 = complex_from_matrices([1, 1, 1], [reshape([0], 1, 1), reshape([2], 1, 1)])
        @test dmatrix(suspension_complex(C2), 3) == reshape([2], 1, 1)
    end

    @testset "suspension of reductions and equivalences (the seven identities)" begin
        rng = Xoshiro(7)
        for t in 1:20
            top = rand(rng, 1:4)
            C = reduced_random_complex(rng, top)
            ρ = minimal_reduction(C, top)
            @test isempty(reduction_failures(ρ, 0:top))
            Sρ = suspension_reduction(ρ)
            @test isempty(reduction_failures(Sρ, 0:top + 1))
            @test check_dd(Sρ.bottom_complex, top + 1)
            # the homology shifts: H_n(S C) = H_{n-1}(C) for n >= 2
            for n in 2:top + 1
                @test Teocalli.homology_group(Sρ.bottom_complex, n) == Teocalli.homology_group(ρ.bottom_complex, n - 1)
            end
            E = equivalence_of(ρ)
            SE = suspension_equivalence(E)
            @test isempty(equivalence_failures(SE, 0:top + 1))
            # a non-trivial left reduction too
            E2 = build_equivalence(elimination_reduction(C, top), ρ)
            @test isempty(equivalence_failures(suspension_equivalence(E2), 0:top + 1))
            # iterated suspension of a reduction
            S2 = suspension_reduction(Sρ)
            @test isempty(reduction_failures(S2, 0:top + 2))
        end
        # trivial reductions stay trivial
        C = reduced_random_complex(rng, 3)
        @test Teocalli.is_trivial_reduction(suspension_reduction(trivial_reduction(C)))
    end

    @testset "suspension of morphisms" begin
        rng = Xoshiro(11)
        for t in 1:10
            top = rand(rng, 1:3)
            C = reduced_random_complex(rng, top)
            S = suspension_complex(C)
            @test Teocalli.is_identity_morphism(suspension_morphism(identity_morphism(C), S, S))
            z = suspension_morphism(zero_morphism(C, C; degree = 1), S, S)
            @test Teocalli.is_zero_morphism(z) && z.degree == 1
            # the differential of C, suspended, is the differential of S on the generators of degree >= 3
            dC = Teocalli.differential(C)
            dS = suspension_morphism(dC, S, S)
            for n in 3:top + 1, id in 1:generator_count(S, n)
                @test apply_to_generator(dS, n, id) == differential_of_generator(S, n, id)
            end
        end
    end

    @testset "the suspension of a coalgebra" begin
        rng = Xoshiro(13)
        for t in 1:12
            top = rand(rng, 1:3)
            C = reduced_random_complex(rng, top)
            co = primitive_coalgebra(C)
            @test isempty(coalgebra_failures(co, 0:top))
            Sco = suspension_coalgebra(co)
            @test isempty(coalgebra_failures(Sco, 0:top + 1))
            # the coproduct is a chain map on the suspension: coproduct d = (d (x) 1 + 1 (x) d) coproduct
            for n in 3:top + 1, id in 1:generator_count(Sco.C, n)
                lhs = apply(Sco.coproduct, differential_of_generator(Sco.C, n, id))
                rhs = Teocalli.differential_of_combination(Sco.tensor, apply_to_generator(Sco.coproduct, n, id))
                @test lhs == rhs
            end
        end
    end
end
