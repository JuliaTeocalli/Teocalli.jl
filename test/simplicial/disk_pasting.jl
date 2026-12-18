# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: disk-pasting of chain complexes, simplicial sets and equivalences.
using Test
using Teocalli
using Teocalli: SimplicialSet, AbstractSimplex, mask, face, sphere, finite_simplicial_set, FiniteCell, simplicial_set_chain_complex, check_simplicial_set, simplicial_set_failures, disk_pasting, chain_complex_disk_pasting,
    equivalence_disk_pasting, morphism_disk_pasting, equivalence_of, minimal_reduction, equivalence_failures, reduction_failures, homology_group, AbelianGroup, generator_count, dmatrix, check_dd,
    make_combination, differential_of_combination, basis, input_model, nondegenerate_counts, complex_from_matrices, term_combination, zero_combination

# the 1-skeleton of M1(p): one vertex, 1-cells M = a_1 (index 1), a_2 .. a_p
dp_circles(p) = finite_simplicial_set(["*"], [FiniteCell(i == 1 ? "M" : "a$i", 1, Tuple{Vector{Int},String}[]) for i in 1:p]; name = "wedge$p")

# M1(p) by p successive disk-pastings: tau_k (k < p) with faces (a_k, a_{k+1}, M), and omega with faces (a_p, *, *)
function dp_moore1(p)
    X = dp_circles(p)
    for k in 1:p - 1
        X = disk_pasting(X, 2, Int32(1000 + k), [AbstractSimplex{Int32}(0, Int32(k)), AbstractSimplex{Int32}(0, Int32(k + 1)), AbstractSimplex{Int32}(0, Int32(1))]; name = "M1($p) tau$k")
    end
    return disk_pasting(X, 2, Int32(1000 + p), [AbstractSimplex{Int32}(0, Int32(p)), AbstractSimplex{Int32}(mask(1), Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1))]; name = "M1($p)")
end

@time @testset "disk pasting" begin
    @testset "M1(p) = S^1 cup_p e^2 by disk-pasting" begin
        for p in 1:6
            X = dp_moore1(p)
            @test check_simplicial_set(X, 3)
            C = simplicial_set_chain_complex(X)
            @test [generator_count(C, n) for n in 0:3] == [1, p, p, 0]
            @test check_dd(C, 3)
            @test homology_group(C, 0) == AbelianGroup(1, Int[])
            @test homology_group(C, 1) == AbelianGroup(0, p == 1 ? Int[] : [p])
            @test homology_group(C, 2) == AbelianGroup(0, Int[])
        end
    end

    @testset "a disk on a circle" begin
        S1 = sphere(1)                                   # one 1-simplex, both faces the base point
        D = disk_pasting(S1, 2, Int32(1007), [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1))])
        C = simplicial_set_chain_complex(D)
        @test [homology_group(C, n) for n in 0:2] == [AbelianGroup(1, Int[]), AbelianGroup(0, Int[]), AbelianGroup(0, Int[])]
        @test basis(C, 2) == Int32[1007]                    # the new simplex first, and alone here
        # two copies of the same attaching map: a 2-sphere's worth of homology appears
        D2 = disk_pasting(D, 2, Int32(1008), [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1))])
        C2 = simplicial_set_chain_complex(D2)
        @test homology_group(C2, 2) == AbelianGroup(1, Int[]) && homology_group(C2, 1) == AbelianGroup(0, Int[])
        @test basis(C2, 2) == Int32[1008, 1007]                # the newest first
    end

    @testset "a generator value that another dimension has is refused" begin
        X = dp_circles(3)
        @test_throws ArgumentError disk_pasting(X, 2, Int32(3), [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(0, Int32(2)), AbstractSimplex{Int32}(0, Int32(1))])     # 3 is a 1-simplex
        @test_throws ArgumentError disk_pasting(X, 2, Int32(1), [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(0, Int32(2)), AbstractSimplex{Int32}(0, Int32(1))])
    end

    @testset "incoherent arguments are refused" begin
        S1 = sphere(1)
        @test_throws ArgumentError disk_pasting(S1, 2, Int32(1007), [AbstractSimplex{Int32}(0, Int32(1))])                       # wrong number of faces
        # a 2-simplex whose faces are not the faces of a simplex: d_0 d_1 != d_0 d_0 on 1-simplices of different vertices cannot occur with one vertex, so use dimension 3
        X = dp_moore1(2)
        bad = [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(mask(2), Int32(1)), AbstractSimplex{Int32}(mask(2), Int32(1)), AbstractSimplex{Int32}(mask(2), Int32(1))]   # faces of a 3-simplex: 2-simplices
        @test_throws ArgumentError disk_pasting(X, 3, Int32(1001), bad)                                                    # d_0 d_1 != d_0 d_0 (and the boundary is not a cycle)
    end

    @testset "chain complexes" begin
        C = complex_from_matrices([1, 2, 1], [zeros(Int, 1, 2), reshape([1, 1], 2, 1)])        # d_2 (x) = (1, 1), d_1 = 0
        bnd = make_combination(C, 1, [(1, 1), (2, -1)])                                               # a cycle (d_1 = 0)
        P = chain_complex_disk_pasting(C, 2, 99, bnd)
        @test basis(P, 2) == [99, 1] && generator_count(P, 1) == 2
        @test check_dd(P, 2)
        @test_throws ArgumentError chain_complex_disk_pasting(C, 3, 5, make_combination(C, 2, [(1, 1)]))        # d(x) != 0
        @test_throws ArgumentError chain_complex_disk_pasting(C, 2, 1, bnd)                                # 1 is already a generator
    end

    @testset "the equivalence of a disk-pasting" begin
        for p in 2:4
            X = dp_circles(p)
            C = simplicial_set_chain_complex(X)
            E = equivalence_of(minimal_reduction(C, 2))
            # paste tau_1 (faces M, a2, M), as a chain-level cell with the boundary 2 M - a2
            boundary = make_combination(C, 1, [(Int32(1), 2), (Int32(2), -1)])
            NE = equivalence_disk_pasting(E, 2, boundary; new_l = Int32(1005), new_t = Int32(1005), new_r = 0)
            @test isempty(equivalence_failures(NE, 0:3))
            @test check_dd(NE.top_complex, 3) && check_dd(NE.right_complex, 3)
            Y = disk_pasting(X, 2, Int32(1005), [AbstractSimplex{Int32}(0, Int32(1)), AbstractSimplex{Int32}(0, Int32(2)), AbstractSimplex{Int32}(0, Int32(1))])
            CY = simplicial_set_chain_complex(Y)
            @test all(n -> homology_group(NE.right_complex, n) == homology_group(CY, n), 0:3)
            # with the chain complex of the pasted simplicial set as left bottom
            NE2 = equivalence_disk_pasting(E, 2, boundary; new_l = Int32(1005), new_t = Int32(1005), new_r = 0, new_left_complex = simplicial_set_chain_complex(Y; M = nothing))
            @test isempty(equivalence_failures(NE2, 0:3))
        end
    end
end
