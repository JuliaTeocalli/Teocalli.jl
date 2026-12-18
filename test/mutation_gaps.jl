# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests found by mutation testing: each checks an edge of src/ (an argument check, a default, a boundary degree) that a non-equivalent mutant changed without the rest of the suite noticing.
using Test
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, build_reduction, Reduction, reduction_failures, elimination_reduction, generator_count, homotopy_groups, homotopy_group, sphere, ResourceBudget,
    to_dict, not_reached, input_model, whitehead_base, fundamental_cocycle, top_dimension, graded_module, chain_complex
include(joinpath(@__DIR__, "algebra", "helpers.jl"))

@testset "tests added after the mutation run" begin
    @testset "build_reduction refuses a morphism with either end wrong" begin
        C = complex_from_matrices([2], Matrix{Int}[]); D = complex_from_matrices([2], Matrix{Int}[])
        id(A, B) = matrix_morphism(A, B, 0, Dict(0 => eyeint(2)))
        h = matrix_morphism(C, C, 1, Dict{Int,Matrix{Int}}())
        @test build_reduction(C, D, id(C, D), id(D, C), h) isa Reduction
        @test_throws ArgumentError build_reduction(C, D, id(C, C), id(D, C), h)       # f: right source, wrong target
        @test_throws ArgumentError build_reduction(C, D, id(D, D), id(D, C), h)       # f: wrong source, right target
        @test_throws ArgumentError build_reduction(C, D, id(C, D), id(D, D), h)       # g: right source, wrong target
        @test_throws ArgumentError build_reduction(C, D, id(C, D), id(C, C), h)       # g: wrong source, right target
    end

    @testset "reduction_failures stops at `limit`, 10 by default" begin
        C = complex_from_matrices([12], Matrix{Int}[])
        bad = build_reduction(C, C, matrix_morphism(C, C, 0, Dict(0 => 2 * eyeint(12))), matrix_morphism(C, C, 0, Dict(0 => eyeint(12))), matrix_morphism(C, C, 1, Dict{Int,Matrix{Int}}()))
        @test length(reduction_failures(bad, 0:0)) == 10
        @test length(reduction_failures(bad, 0:0; limit = 3)) == 3
        @test length(reduction_failures(bad, 0:0; limit = 40)) > 10
    end

    @testset "elimination_reduction on a complex whose top degree is N" begin
        M = graded_module(Int; basis = n -> (0 <= n <= 2 ? (1:2) : (1:0)), maxdeg = 2, name = "truncated at 2")
        C = chain_complex(M, (n, j) -> Tuple{Int,Int}[]; name = "truncated at 2")
        ρ = elimination_reduction(C, 2)
        @test [generator_count(ρ.bottom_complex, n) for n in 0:2] == [2, 2, 2]
        @test_throws ArgumentError elimination_reduction(C, 3)
    end

    @testset "the tower driver's edges" begin
        r = homotopy_groups(sphere(3), 4; verbose = false)
        @test_throws ArgumentError homotopy_group(r, 1)
        d = to_dict(r)["degrees"]
        @test d["2"]["stage"] == 1 && haskey(d["2"], "stage_homology") && d["4"]["stage"] == 2
        nr = not_reached(3, :product, "why")
        @test nr.seconds == 0.0 && nr.cumulative_seconds == 0.0 && nr.peak_live == 0 && nr.peak_heap == 0 && nr.stage == 0 && nr.status === :not_computed
        s2 = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
        r2 = homotopy_groups(s2, 2; verbose = false)                              # n = 2 is the smallest allowed
        @test length(r2.degrees) == 1 && homotopy_group(r2, 2) == AbelianGroup(1, Int[])
        rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]
        rn = homotopy_groups([[1, 2], [2, 3], [1, 3]], 2; verbose = false)         # pi_1 = Z: refused, one degree reported
        @test length(rn.degrees) == 1 && rn.degrees[1].status === :not_computed && rn.degrees[1].k == 2
        rc = homotopy_groups(rp2, 2; verbose = false)                             # pi_1 = Z/2: the tower runs on the universal cover
        @test length(rc.degrees) == 1 && rc.degrees[1].status === :computed && homotopy_group(rc, 2) == AbelianGroup(1, Int[]) && rc.method["cover"]["order"] == 2
    end

    @testset "fundamental_cocycle: the first summand by default, no summand 0" begin
        X = input_model([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]], :contractible)
        S = whitehead_base(X; top = top_dimension(X))
        @test fundamental_cocycle(S, 2) !== nothing
        @test_throws ArgumentError fundamental_cocycle(S, 2, 0)
        @test_throws ArgumentError fundamental_cocycle(S, 2, 2)
    end
end
