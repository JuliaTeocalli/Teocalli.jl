# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the suspension of simplicial sets and the Alexander-Whitney coalgebra.
using Test
using Teocalli
using Teocalli: SimplicialSet, AbstractSimplex, mask, face, sphere, moore, real_projective_bar_model, input_model, simplicial_set_chain_complex, check_simplicial_set, simplicial_set_failures, suspension, simplicial_set_coalgebra,
    suspension_simplicial_set_coalgebra, suspension_complex, suspension_equivalence, equivalence_of, minimal_reduction, equivalence_failures, coalgebra_failures, dmatrix, generator_count,
    homology_group, AbelianGroup, SBase, S_BASE_GENERATOR, apply_to_generator, apply, terms, differential_of_generator, differential_of_combination, check_dd, nondegenerate_counts, basis, generator, interner

sus_subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in sus_subsets(v - 1, k - 1)]
sus_sphere(d) = [collect(s) for s in sus_subsets(d + 2, d + 1)]
sus_rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]
sus_torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(sus_torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])

sus_homology(C, top) = [homology_group(C, n) for n in 0:top]

@time @testset "simplicial suspension" begin
    sets = [("S^2", input_model(sus_sphere(2), :contractible), 3), ("S^3", input_model(sus_sphere(3), :contractible), 4), ("RP^2", input_model(sus_rp2, :contractible), 3),
            ("torus", input_model(sus_torus7, :contractible), 3), ("sphere(2)", sphere(2), 3), ("sphere(3)", sphere(3), 4), ("moore(2,2)", moore(2, 2), 3), ("RP^inf (to 4)", real_projective_bar_model(), 4)]
    @testset "$nm" for (nm, X, top) in sets
        SX = suspension(X)
        @test check_simplicial_set(SX, top + 1)
        C = simplicial_set_chain_complex(X); SC = simplicial_set_chain_complex(SX)
        # the chain complex of the suspension is the suspension of the chain complex (same generators in the same order, same boundary)
        S2 = suspension_complex(C)
        @test [generator_count(SC, n) for n in 0:top + 1] == [generator_count(S2, n) for n in 0:top + 1]
        @test all(n -> dmatrix(SC, n) == dmatrix(S2, n), 1:top + 1)
        @test check_dd(SC, top + 1)
        # the homology shifts
        h = sus_homology(C, top); hs = sus_homology(SC, top + 1)
        @test hs[1] == AbelianGroup(1, Int[]) && hs[2] == AbelianGroup(0, Int[])
        for n in 2:top + 1
            @test hs[n + 1] == h[n]
        end
        # the faces: d_n is the base point, and a face of the suspended simplex never raises the dimension of the generator
        for n in 2:top + 1, g in basis(SX.basis === nothing ? C : SC, n)
            @test face(SX, n, AbstractSimplex{eltype(SX.basis(n))}(0, g), n) == AbstractSimplex{eltype(SX.basis(n))}(mask(n - 1), S_BASE_GENERATOR)
        end
    end

    @testset "suspension of spheres" begin
        for d in 1:4
            S = sphere(d); SS = suspension(S)
            C = simplicial_set_chain_complex(SS)
            @test [generator_count(C, n) for n in 0:d + 1] == [1; zeros(Int, d); 1]
            @test homology_group(C, d + 1) == AbelianGroup(1, Int[])
        end
        SSS = suspension(suspension(sphere(2)))
        @test nondegenerate_counts(SSS, 4) == [1, 0, 0, 0, 1]
        @test check_simplicial_set(SSS, 4)
    end

    @testset "a simplicial set with several vertices is refused" begin
        @test_throws ArgumentError suspension(input_model(sus_sphere(2), :raw))
        X = input_model(sus_rp2, :raw)
        @test_throws ArgumentError suspension(X)
    end

    @testset "the Alexander-Whitney coalgebra" begin
        for (nm, X, top) in [("S^2", input_model(sus_sphere(2), :contractible), 2), ("S^3", input_model(sus_sphere(3), :contractible), 3), ("RP^2", input_model(sus_rp2, :contractible), 2),
                             ("torus", input_model(sus_torus7, :contractible), 2), ("sphere(2)", sphere(2), 2), ("moore(2,2)", moore(2, 2), 3), ("RP^inf", real_projective_bar_model(), 4),
                             ("RP^2 reduce", input_model(sus_rp2, :reduce), 2)]
            co = simplicial_set_coalgebra(X)
            @test isempty(coalgebra_failures(co, 0:top))
            # a chain map: coproduct d = d coproduct
            for n in 1:top, id in 1:generator_count(co.C, n)
                @test apply(co.coproduct, differential_of_generator(co.C, n, id)) == differential_of_combination(co.tensor, apply_to_generator(co.coproduct, n, id))
            end
        end
    end

    @testset "the diagonal of a suspension is primitive, and is the suspension of the diagonal" begin
        for (nm, X, top) in [("sphere(2)", sphere(2), 3), ("RP^2", input_model(sus_rp2, :contractible), 3), ("moore(2,2)", moore(2, 2), 3), ("torus", input_model(sus_torus7, :contractible), 2)]
            SX = suspension(X)
            c1 = simplicial_set_coalgebra(SX)                       # the Alexander-Whitney diagonal of the faces of the suspension
            c2 = suspension_simplicial_set_coalgebra(X)             # the suspension of the diagonal of X
            @test isempty(coalgebra_failures(c2, 0:top + 1))
            @test isempty(coalgebra_failures(c1, 0:top + 1))
            for n in 0:top + 1, id in 1:generator_count(c1.C, n)
                @test collect(terms(apply_to_generator(c1.coproduct, n, id))) == collect(terms(apply_to_generator(c2.coproduct, n, id)))
            end
        end
    end

    @testset "the equivalence of a suspension" begin
        for (nm, X, top) in [("S^2", input_model(sus_sphere(2), :contractible), 2), ("RP^2", input_model(sus_rp2, :contractible), 2), ("moore(2,2)", moore(2, 2), 3)]
            C = simplicial_set_chain_complex(X)
            E = equivalence_of(minimal_reduction(C, top))
            SE = suspension_equivalence(E)
            @test isempty(equivalence_failures(SE, 0:top + 1))
            @test all(n -> homology_group(SE.right_complex, n) == homology_group(simplicial_set_chain_complex(suspension(X)), n), 0:top + 1)
        end
    end
end
