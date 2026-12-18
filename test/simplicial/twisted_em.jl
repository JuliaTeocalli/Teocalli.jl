# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: twisted products with fibre K(Z,1) and K(Z/2,1) over S^2 and S^2 x S^2: the homology of the total space through its effective homology,
# against known spaces and, for the effective fibre K(Z/2,1), against the total space itself.
using Test
using Teocalli
using Teocalli: AbstractSimplex, EMZ1Generator, sphere, cartesian_product, simplicial_set_chain_complex, product_complexes, minimal_reduction, equivalence_of, fibration_total_effective_homology, fibration_total,
    cocycle_twisting, twisting_simplex_rule, homology, homology_group, AbelianGroup, check_simplicial_set, interner, term_combination, intern!, generator_count, z_bar_abstract_simplex, z2_bar_abstract_simplex

Zg(r) = AbelianGroup(r, Int[])

function total_homology(B, chi, modulus, N; top)
    fib, K1 = cocycle_twisting(B, chi; modulus)
    CB = simplicial_set_chain_complex(B)
    pc = product_complexes(B, K1.group.set; CX = CB, CY = K1.chains)
    E = fibration_total_effective_homology(fib, pc, equivalence_of(minimal_reduction(CB, top)), K1.effective_equivalence)
    return [homology_group(E.right_complex, n) for n in 0:N], fib, K1
end

@testset "twisted products over spheres" begin
    @testset "S^2, the generator, fibre K(Z,1): H = H(S^3); fibre K(Z/2,1)" begin
        B = sphere(2)
        H, fib, K1 = total_homology(B, g -> 1, 0, 7; top = 2)
        @test H == [Zg(1), Zg(0), Zg(0), Zg(1), Zg(0), Zg(0), Zg(0), Zg(0)]
        @test Teocalli.twisting_simplex_rule(B, g -> 1)(2, Int32(1)) == z_bar_abstract_simplex([1])
        H2, fib2, K2 = total_homology(B, g -> 1, 2, 7; top = 2)
        @test H2 == [Zg(1), Zg(0), Zg(1), AbelianGroup(0, [4]), Zg(0), AbelianGroup(0, [4]), Zg(0), AbelianGroup(0, [4])]   # the nontrivial K(Z/2,1)-fibration over S^2
        # the total space is effective for the effective fibre K(Z/2,1): its homology directly agrees
        T = fibration_total(fib2)
        @test check_simplicial_set(T, 5)
        @test [homology_group(simplicial_set_chain_complex(T), n) for n in 0:5] == H2[1:6]
        # an even cochain is a trivial twisting mod 2: the total space is S^2 x K(Z/2,1), H = Kunneth
        H0, _, _ = total_homology(B, g -> 2, 2, 5; top = 2)
        RP = [Zg(1), AbelianGroup(0, [2]), Zg(0), AbelianGroup(0, [2]), Zg(0), AbelianGroup(0, [2])]
        @test H0 == [Teocalli.kunneth([Zg(1), Zg(0), Zg(1)], RP, k) for k in 0:5]
    end

    @testset "S^2 x S^2 with a primitive class of its own: H = H(S^3 x S^2)" begin
        B = cartesian_product(sphere(2), sphere(2))
        CB = simplicial_set_chain_complex(B)
        H2 = homology(CB, 2)
        @test length(H2.cocycles) == 2
        for i in 1:2
            phi = H2.cocycles[i]
            chi = g -> phi(term_combination(2, intern!(interner(CB.graded_module, 2), g)))
            fib, K1 = cocycle_twisting(B, chi)
            pc = product_complexes(B, K1.group.set; CX = CB, CY = K1.chains)
            E = fibration_total_effective_homology(fib, pc, equivalence_of(minimal_reduction(CB, 4)), K1.effective_equivalence)
            @test [homology_group(E.right_complex, n) for n in 0:7] == [Zg(1), Zg(0), Zg(1), Zg(1), Zg(0), Zg(1), Zg(0), Zg(0)]
        end
    end
end
