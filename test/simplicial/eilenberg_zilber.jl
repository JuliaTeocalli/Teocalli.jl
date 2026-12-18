# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the Eilenberg-Zilber reduction and the effective homology of Cartesian products.
using Test
using Teocalli
using Teocalli: AbelianGroup, ProductSimplex, TensorGenerator, sphere, moore, delta, simplicial_set_chain_complex, homology_group, check_dd, generator_count, product_complexes,
    eilenberg_zilber, aw, eml, phi, shuffle_sign, reduction_failures, equivalence_failures, minimal_reduction, equivalence_of, cartesian_product_effective_homology,
    kunneth, apply_to_generator, term_combination, interner, generator, compose, mask

@testset "Eilenberg-Zilber" begin
    @testset "shuffle_sign" begin
        # the sign of a shuffle as a loop (factor -1, flipped at each set bit met below the top one, applied at each clear bit) in closed form: every
        # clear bit j below the top one contributes (-1)^(1 + number of set bits between j and the top one)
        closed(d) = d == 0 ? 1 : prod((-1)^(1 + count(k -> (d >> k) & 1 == 1, j + 1:Base.top_set_bit(d) - 2)) for j in 0:Base.top_set_bit(d) - 2 if (d >> j) & 1 == 0; init = 1)
        @test all(shuffle_sign(d) == closed(d) for d in 0:1023)
        @test [shuffle_sign(d) for d in 0:7] == [1, 1, -1, 1, 1, -1, 1, 1]
        @test shuffle_sign(0) == 1 && shuffle_sign(1) == 1
    end

    @testset "the seven identities, in every degree" begin
        cases = [(delta(1), delta(1)), (delta(2), delta(1)), (delta(2), delta(2)), (sphere(1), sphere(1)), (sphere(2), sphere(3)),
                 (sphere(2), sphere(2)), (moore(2, 1), sphere(2)), (moore(2, 1), moore(2, 1)), (moore(3, 3), sphere(1)), (delta(3), delta(1))]
        for (X, Y) in cases
            pc = product_complexes(X, Y)
            top = length(Teocalli.basis(pc.CX.graded_module, 0)) >= 0 ? maximum(n for n in 0:8 if generator_count(pc.CX, n) > 0) + maximum(n for n in 0:8 if generator_count(pc.CY, n) > 0) : 0
            ρ = eilenberg_zilber(pc)
            @test check_dd(pc.CP, top + 1) && check_dd(pc.TP, top + 1)
            @test isempty(reduction_failures(ρ, 0:top + 1))
        end
    end

    @testset "AW on the two triangles of the square, the shuffle map eml back" begin
        pc = product_complexes(delta(1), delta(1))
        I2 = interner(pc.CP.graded_module, 2)
        id_of(c) = Teocalli.intern!(I2, c)
        # (s_1 e, s_0 e) goes to e (x) e, (s_0 e, s_1 e) to 0 (see the header of EilenbergZilber.jl)
        a = apply_to_generator(aw(pc), 2, id_of(ProductSimplex(2, 3, 1, 3)))
        @test collect(Teocalli.terms(a)) == [(Teocalli.intern!(interner(pc.TP.graded_module, 2), TensorGenerator(1, 1, 1)), 1)]
        @test iszero(apply_to_generator(aw(pc), 2, id_of(ProductSimplex(1, 3, 2, 3))))
        # eml(e (x) e) = the two triangles with the shuffle signs: (s_1 e, s_0 e) - (s_0 e, s_1 e)
        m = apply_to_generator(eml(pc), 2, Teocalli.intern!(interner(pc.TP.graded_module, 2), TensorGenerator(1, 1, 1)))
        @test Dict(generator(I2, i) => k for (i, k) in Teocalli.terms(m)) == Dict(ProductSimplex(2, 3, 1, 3) => 1, ProductSimplex(1, 3, 2, 3) => -1) ||
              Dict(generator(I2, i) => k for (i, k) in Teocalli.terms(m)) == Dict(ProductSimplex(2, 3, 1, 3) => -1, ProductSimplex(1, 3, 2, 3) => 1)
    end

    @testset "effective homology of the product; Kunneth" begin
        Z, O = AbelianGroup(1, Int[]), AbelianGroup(0, Int[])
        for (X, Y, topx, topy) in [(sphere(2), sphere(3), 2, 3), (moore(2, 1), sphere(2), 2, 2), (moore(2, 1), moore(2, 1), 2, 2), (sphere(1), moore(3, 3), 1, 4)]
            pc = product_complexes(X, Y)
            EX = equivalence_of(minimal_reduction(pc.CX, topx)); EY = equivalence_of(minimal_reduction(pc.CY, topy))
            E = cartesian_product_effective_homology(pc, EX, EY)
            top = topx + topy
            @test E.left_complex.graded_module === pc.CP.graded_module
            @test isempty(equivalence_failures(E, 0:top + 1))
            hx = [homology_group(pc.CX, n) for n in 0:topx]; hy = [homology_group(pc.CY, n) for n in 0:topy]
            @test [homology_group(E.right_complex, n) for n in 0:top] == [kunneth(hx, hy, n) for n in 0:top]
            @test [homology_group(pc.CP, n) for n in 0:top] == [kunneth(hx, hy, n) for n in 0:top]
        end
        @test_throws ArgumentError cartesian_product_effective_homology(product_complexes(sphere(2), sphere(2)), equivalence_of(minimal_reduction(simplicial_set_chain_complex(sphere(2)), 2)),
                                                  equivalence_of(minimal_reduction(simplicial_set_chain_complex(sphere(2)), 2)))
    end
end
