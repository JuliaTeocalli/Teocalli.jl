# SPDX-License-Identifier: GPL-3.0-or-later
# Precompile workload: a minimal run through the hot generic paths (chain complexes of simplicial sets, minimal
# reductions with a torsion class, Eilenberg-Zilber and the effective homology of a product, the reduction identities) so that
# their compilation is cached with the package. It computes nothing that is kept.
using PrecompileTools

@compile_workload begin
    for (X, Y, tx, ty) in ((sphere(2), moore(2, 1), 2, 2), (sphere(1), sphere(2), 1, 2))
        pc = product_complexes(X, Y)
        EX = equivalence_of(minimal_reduction(pc.CX, tx))
        EY = equivalence_of(minimal_reduction(pc.CY, ty))
        E = cartesian_product_effective_homology(pc, EX, EY)
        ρ = eilenberg_zilber(pc)
        reduction_failures(ρ, 0:tx + ty + 1)
        check_dd(pc.CP, tx + ty + 1)
        for n in 0:tx + ty
            homology_group(pc.CP, n)
        end
    end
    # suspensions (chain complexes, reductions, simplicial sets, coalgebras), the cobar construction and the effective homology of a loop space
    let X = sphere(2), C = simplicial_set_chain_complex(sphere(2))
        SX = suspension(X)
        S = suspension_complex(C)
        ρ = minimal_reduction(C, 2)
        reduction_failures(suspension_reduction(ρ), 0:3)
        coalgebra_failures(suspension_simplicial_set_coalgebra(X), 0:3)
        co = simplicial_set_coalgebra(X, C)
        coalgebra_failures(co, 0:2)
        B = cobar(co)
        for n in 0:3
            homology_group(B, n)
        end
        E = equivalence_of(ρ)
        equivalence_failures(cobar_equivalence(E, co), 0:3)
        F = loop_space_effective_homology(X, E)
        for n in 0:3
            homology_group(F.right_complex, n)
        end
        moore_space(3, 2)
        simplicial_set_chain_complex(SX)
    end
    # pushouts, remove-covers, the pointed pushout and its effective homology
    let u = point_simplicial_set(), Y = sphere(2), Z = moore(2, 2)
        Cu = simplicial_set_chain_complex(u); Eu = equivalence_of(minimal_reduction(Cu, 0))
        EY = equivalence_of(minimal_reduction(simplicial_set_chain_complex(Y), 2)); EZ = equivalence_of(minimal_reduction(simplicial_set_chain_complex(Z), 3))
        f = SimplicialMorphism{Int32,Int32}("triv", u, Y, (m, g) -> AbstractSimplex{Int32}(0, Y.base_point)); g = SimplicialMorphism{Int32,Int32}("triv", u, Z, (m, g) -> AbstractSimplex{Int32}(0, Z.base_point))
        E, Q = pointed_pushout_equivalence(f, g, Eu, EY, EZ)
        equivalence_failures(E, 0:3)
        X = sphere(2); CX = simplicial_set_chain_complex(X); EX = equivalence_of(minimal_reduction(CX, 2))
        pc = product_complexes(X, delta(1); CX = CX)
        equivalence_failures(remove_covers_equivalence(X, EX; pc), 0:3)
        homology_group(simplicial_set_chain_complex(simplicial_join(sphere(2), sphere(2))), 3)
    end
    # filtered complexes, spectral sequences, bicomplexes
    let C = complex_from_matrices([1, 1, 1, 0, 0, 0, 0], [zeros(Int, 1, 1), reshape([2], 1, 1), zeros(Int, 1, 0), zeros(Int, 0, 0), zeros(Int, 0, 0), zeros(Int, 0, 0)])
        F = filtered_complex(C, (n, i) -> n == 2 ? 2 : 0)
        check_filtration(F, 3)
        spectral_sequence_group(F, 1, 2, 0); dr_invariants(dr_map(F, 2, 2, 0)); spectral_sequence_infinity(F, 0, 1); spectral_sequence_convergence(F, 1)
        convergence_failures(F, 1)
    end
end
