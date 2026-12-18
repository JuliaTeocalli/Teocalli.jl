# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: simplicial groups, twisted Cartesian products and the Brown reduction.
# The fibre is the hand-built simplicial group B(Z/p) of test/simplicial/twisted_fixture.jl (a K(Z/p, 1)).
using Test
using Teocalli
using Teocalli: AbelianGroup, AbstractSimplex, ProductSimplex, sphere, simplicial_set_chain_complex, check_simplicial_set, check_dd, generator_count, homology_group, product_complexes, a_group_multiplication4,
    simplicial_group_failures, fibration, fibration_total, fibration_dtau_d, total_chain_complex, brown_reduction, left_serre_effective_homology,
    fibration_total_effective_homology, eilenberg_zilber, reduction_failures, equivalence_failures, minimal_reduction, equivalence_of, apply_to_generator, morphism_subtract,
    differential, kunneth, tw_a_simplex_rule3, mask, cartesian_product, PerturbationSeriesError, is_zero_morphism
include("twisted_fixture.jl")

@testset "twisted products" begin
    @testset "the fixture is a simplicial abelian group" begin
        for p in (2, 3, 4)
            G = bar_group(p)
            @test check_simplicial_set(G.set, 4)
            @test isempty(simplicial_group_failures(G, 3))
            @test [generator_count(simplicial_set_chain_complex(G.set), n) for n in 0:4] == [(p - 1)^n for n in 0:4]
        end
        # B(Z/2) is RP^infinity: H_n = Z, Z/2, 0, Z/2, 0 ...
        C = simplicial_set_chain_complex(bar_group(2).set)
        @test [homology_group(C, n) for n in 0:5] == [AbelianGroup(1, Int[]), AbelianGroup(0, [2]), AbelianGroup(0, Int[]), AbelianGroup(0, [2]), AbelianGroup(0, Int[]), AbelianGroup(0, [2])]
    end

    @testset "tw_a_simplex_rule3" begin
        G = bar_group(3); B = sphere(2)
        fib = fibration(B, G, sphere_twist(2))
        # the unit when the last degeneracy occurs; tau of the nondegenerate part, degenerated, otherwise
        @test tw_a_simplex_rule3(fib.twist, 2, AbstractSimplex{Int32}(0, Int32(1)), 0) == AbstractSimplex{Int}(0, 2)
        @test tw_a_simplex_rule3(fib.twist, 3, AbstractSimplex{Int32}(0b100, Int32(1)), 0) == AbstractSimplex{Int}(mask(2), 0)       # eta_2 on the 2-simplex: the unit
        @test tw_a_simplex_rule3(fib.twist, 3, AbstractSimplex{Int32}(0b001, Int32(1)), 0) == AbstractSimplex{Int}(0b001, 2)         # eta_0 on S_2: eta_0 of tau(S_2)
    end

    @testset "S^2 twisted by B(Z/p): the total space, the perturbation, the Brown reduction" begin
        for (p, a) in [(2, 1), (3, 1), (3, 2)]
            G = bar_group(p); B = sphere(2)
            fib = fibration(B, G, sphere_twist(a))
            pc = product_complexes(B, G.set)
            T = fibration_total(fib); CT = total_chain_complex(fib, pc)
            top = 4
            @test check_simplicial_set(T, top + 1) && check_dd(CT, top + 1)
            @test CT.graded_module === pc.CP.graded_module
            δ = fibration_dtau_d(fib, pc)
            # delta is d_total - d_product, and is not zero
            D = morphism_subtract(differential(CT), differential(pc.CP))
            for n in 1:top, id in 1:generator_count(pc.CP, n)
                @test apply_to_generator(δ, n, id) == apply_to_generator(D, n, id)
            end
            @test any(!iszero(apply_to_generator(δ, 2, id)) for id in 1:generator_count(pc.CP, 2))
            ρ, δB = brown_reduction(fib, pc)
            @test ρ.top_complex === CT || ρ.top_complex.graded_module === CT.graded_module
            @test isempty(reduction_failures(ρ, 0:top - 1))
            # the three homologies agree: total space, bottom of the Brown reduction
            ht = [homology_group(CT, n) for n in 0:top - 1]
            @test ht == [homology_group(ρ.bottom_complex, n) for n in 0:top - 1]
            @test ht[1] == AbelianGroup(1, Int[]) && ht[2] == AbelianGroup(0, Int[])                       # H_1 = 0: the twist kills pi_1
            @test ht[3] == AbelianGroup(1, Int[])                                                        # H_2 = Z (index-p subgroup)
        end
    end

    @testset "an untwisted fibration is the product, with the Eilenberg-Zilber reduction" begin
        G = bar_group(2); B = sphere(2)
        fib = fibration(B, G, (m, g) -> AbstractSimplex{Int}(mask(m - 1), 0))
        pc = product_complexes(B, G.set)
        @test all(iszero(apply_to_generator(fibration_dtau_d(fib, pc), n, id)) for n in 1:4 for id in 1:generator_count(pc.CP, n))
        ρ, δB = brown_reduction(fib, pc)
        ez = eilenberg_zilber(pc)
        for n in 0:3, id in 1:generator_count(pc.CP, n)
            @test apply_to_generator(ρ.f, n, id) == apply_to_generator(ez.f, n, id) && apply_to_generator(ρ.h, n, id) == apply_to_generator(ez.h, n, id)
        end
        @test [homology_group(ρ.bottom_complex, n) for n in 0:4] == [kunneth([homology_group(simplicial_set_chain_complex(B), n) for n in 0:2], [homology_group(pc.CY, n) for n in 0:4], n) for n in 0:4]
    end

    @testset "the base is a product: pullback of the twisting" begin
        G = bar_group(2)
        base_pc = product_complexes(sphere(2), sphere(2))
        tau1 = fibration(sphere(2), G, sphere_twist(1)).twist
        fib = fibration(base_pc.P, G, pullback_twist(tau1, 0))
        pc = product_complexes(base_pc.P, G.set)
        CT = total_chain_complex(fib, pc)
        @test check_simplicial_set(fibration_total(fib), 4) && check_dd(CT, 4)
        ρ, δB = brown_reduction(fib, pc)
        @test isempty(reduction_failures(ρ, 0:3))
        @test [homology_group(CT, n) for n in 0:3] == [homology_group(ρ.bottom_complex, n) for n in 0:3]
    end

    @testset "effective homology of the total space" begin
        G = bar_group(2); B = sphere(2)
        fib = fibration(B, G, sphere_twist(1))
        pc = product_complexes(B, G.set)
        EB = equivalence_of(minimal_reduction(pc.CX, 2)); EG = equivalence_of(minimal_reduction(Teocalli.truncate_degree(pc.CY, 5), 5))
        E = fibration_total_effective_homology(fib, pc, EB, EG)
        CT = total_chain_complex(fib, pc)
        @test isempty(equivalence_failures(E, 0:3))
        @test [homology_group(E.right_complex, n) for n in 0:3] == [homology_group(CT, n) for n in 0:3]
        @test_throws ArgumentError fibration_total_effective_homology(fib, pc, EG, EB)
    end
end
