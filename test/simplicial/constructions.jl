# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: spaces and their constructions (maps from data, wedge, cofiber, quotient, skeleta, products, suspension, projective spaces,
# named spaces, facet inputs): simplex counts, simplicial identities, homology by both routes, and homotopy groups of small cases.
using Test
using Teocalli
using Teocalli: Space, SpaceMap, sphere, delta, simplicial_map, simplicial_map_failures, finite_simplicial_set, FiniteCell, AbstractSimplex, mask, space_homology,
    effective_homology, pi1_status, to_dict, AbelianGroup, SimplicialMorphism, wedge, ∨, ×, cofiber, mapping_cone, quotient, skeleton, skeleton_inclusion,
    product, suspension, moore_space, real_projective_bar_model, check_simplicial_set, equivalence_failures, geometric_simplices_simplicial_subset, top_dimension, is_finite, homotopy_groups, real_projective_space, stunted_projective_space, em_space

const Z_ = AbelianGroup(1, Int[]); const O_ = AbelianGroup(0, Int[]); Zm(m) = AbelianGroup(0, [m])

"The circle with `p` vertices and `p` edges `v_i -> v_{i+1}` (d_0 the end, d_1 the start)."
pcircle(p) = finite_simplicial_set(["v$i" for i in 1:p], [FiniteCell("e$i", 1, [(Int[], "v$(mod1(i + 1, p))"), (Int[], "v$i")]) for i in 1:p]; name = "C$p")
"The degree-p map from the p-edge circle onto the one-vertex circle: every vertex to the base point, every edge to the 1-simplex."
degree_map(p) = simplicial_map(pcircle(p), sphere(1), vcat([(0, Int32(i)) => AbstractSimplex{Int32}(0, Int32(1)) for i in 1:p], [(1, Int32(i)) => AbstractSimplex{Int32}(0, Int32(1)) for i in 1:p]); name = "deg$p")

simplex_counts_ok(S, c) = [length(S.set.basis(d)) for d in 0:length(c) - 1] == c && top_dimension(S.set) == length(c) - 1

@time @testset "constructions" begin
    @testset "spaces" begin
        S = Space(sphere(3))
        @test sprint(show, S) == "Space S^3 (finite: 1, 0, 0, 1 nondegenerate simplices by dimension)"
        @test to_dict(S)["counts"] == [1, 0, 0, 1]
        @test space_homology(S, 4) == [Z_, O_, O_, Z_, O_] == space_homology(S, 4; route = :effective_homology)
        @test effective_homology(S).left_complex === S.chains
        @test pi1_status(S) === :trivial && pi1_status(Space(sphere(1))) === :unknown && pi1_status(Space(pcircle(3))) === :unknown
        @test_throws ArgumentError Space(sphere(2); pi1 = :maybe)
    end

    @testset "simplicial maps from data" begin
        for p in (2, 3, 5)
            f = degree_map(p)
            @test f isa SimplicialMorphism && isempty(simplicial_map_failures(f, 1))
        end
        # the same map by the names of the cells
        S1n = finite_simplicial_set(["*"], [FiniteCell("a", 1, Tuple{Vector{Int},String}[])]; name = "S1")
        imgs = merge(Dict("v$i" => (Int[], "*") for i in 1:3), Dict("e$i" => (Int[], "a") for i in 1:3))
        @test simplicial_map(pcircle(3), S1n, imgs) isa SimplicialMorphism
        # a degenerate image of an edge: the constant map
        @test simplicial_map(pcircle(3), S1n, merge(Dict("v$i" => (Int[], "*") for i in 1:3), Dict("e$i" => (Int[], "*") for i in 1:3))) isa SimplicialMorphism
        # refused: the swap of the ends of the edge of Delta^1 (faces and base point), a missing image, a name of the wrong dimension
        D = delta(1)
        e = try simplicial_map(D, D, [(0, 1) => AbstractSimplex{Int}(0, 2), (0, 2) => AbstractSimplex{Int}(0, 1), (1, 3) => AbstractSimplex{Int}(0, 3)]); nothing catch err; err end
        @test e isa ArgumentError && occursin("base point", e.msg) && occursin("d_0", e.msg)
        @test_throws ArgumentError simplicial_map(D, D, [(0, 1) => AbstractSimplex{Int}(0, 1)])
        @test_throws ArgumentError simplicial_map(pcircle(3), S1n, merge(Dict("v$i" => (Int[], "a") for i in 1:3), Dict("e$i" => (Int[], "a") for i in 1:3)))
        # on spaces: a SpaceMap
        @test simplicial_map(Space(pcircle(2)), Space(sphere(1)), [(0, Int32(1)) => AbstractSimplex{Int32}(0, Int32(1)), (0, Int32(2)) => AbstractSimplex{Int32}(0, Int32(1)),
                                                                   (1, Int32(1)) => AbstractSimplex{Int32}(0, Int32(1)), (1, Int32(2)) => AbstractSimplex{Int32}(0, Int32(1))]) isa SpaceMap
    end
    @testset "wedge" begin
        W = sphere(2) ∨ sphere(3)
        @test W isa Space && simplex_counts_ok(W, [1, 0, 1, 1]) && check_simplicial_set(W.set, 4)
        @test space_homology(W, 4) == [Z_, O_, Z_, Z_, O_] == space_homology(W, 4; route = :effective_homology)
        E = effective_homology(W)
        @test E.left_complex === W.chains && isempty(equivalence_failures(E, 0:3))
        @test pi1_status(W) === :trivial && pi1_status(sphere(1) ∨ sphere(2)) === :unknown
        @test to_dict(W)["recipe"] == Any["wedge", Any["set", "S^2"], Any["set", "S^3"]]
        W3 = W ∨ moore_space(3, 2)                           # a wedge of a wedge
        @test space_homology(W3, 4) == [Z_, O_, AbelianGroup(1, [3]), Z_, O_] == space_homology(W3, 4; route = :effective_homology)
    end

    @testset "cofiber" begin
        for p in (2, 3, 5)
            Cf = cofiber(degree_map(p))
            @test check_simplicial_set(Cf.set, 2) && length(Cf.set.basis(0)) == 1
            @test space_homology(Cf, 3) == [Z_, Zm(p), O_, O_] == space_homology(Cf, 3; route = :effective_homology) == space_homology(Space(moore_space(p, 1)), 3)
            @test isempty(equivalence_failures(effective_homology(Cf), 0:1))
        end
        @test mapping_cone === cofiber
        # a map that does not keep the base point is refused
        D = delta(1)
        bad = SimplicialMorphism{Int,Int}("bad", D, D, (m, g) -> m == 0 ? AbstractSimplex{Int}(0, 2) : AbstractSimplex{Int}(1, 2))
        @test_throws ArgumentError cofiber(bad)
    end

    @testset "skeleta and quotients" begin
        RP5 = Space(real_projective_bar_model(1, 6))
        sk = skeleton(RP5, 2)
        @test top_dimension(sk.set) == 2 && check_simplicial_set(sk.set, 3) && space_homology(sk, 3) == [Z_, Zm(2), O_, O_]
        @test skeleton_inclusion(RP5, 2).source.set.basis(2) == RP5.set.basis(2)
        q = quotient(skeleton_inclusion(RP5, 2))
        qc = quotient(skeleton_inclusion(RP5, 2); route = :cofiber)
        expected = [Z_, O_, O_, Zm(2), O_, Z_, O_]
        @test check_simplicial_set(q.set, 6) && length(q.set.basis(0)) == 1
        @test space_homology(q, 6) == expected == space_homology(qc, 6) == space_homology(qc, 6; route = :effective_homology) == space_homology(Space(real_projective_bar_model(3, 6)), 6)
        # a subcomplex that misses a vertex: the collapse is refused, the cofiber is defined
        A, incl = geometric_simplices_simplicial_subset(pcircle(3), 1, Int32[1])
        @test_throws ArgumentError quotient(incl)
        @test space_homology(quotient(incl; route = :cofiber), 2) == [Z_, Z_, O_]
        # a map that is not an inclusion
        @test_throws ArgumentError quotient(degree_map(2))
    end

    @testset "products" begin
        P = Space(sphere(2)) × sphere(3)
        @test P isa Space && effective_homology(P).left_complex === P.chains
        @test space_homology(P, 6) == [Z_, O_, Z_, Z_, O_, Z_, O_] == space_homology(P, 6; route = :effective_homology)
        @test isempty(equivalence_failures(effective_homology(P), 0:3))
        @test pi1_status(P) === :trivial && top_dimension(P.set) == 5
        M = moore_space(2, 2) × moore_space(3, 2)            # Kunneth: Tor(Z/2, Z/3) = 0, Z/2 (x) Z/3 = 0
        @test space_homology(M, 6) == space_homology(M, 6; route = :effective_homology) == [Z_, O_, Zm(6), O_, O_, O_, O_]
    end

    @testset "suspension" begin
        S = suspension(Space(sphere(2)))
        @test space_homology(S, 4) == [Z_, O_, O_, Z_, O_] == space_homology(S, 4; route = :effective_homology) && pi1_status(S) === :trivial
        @test isempty(equivalence_failures(effective_homology(S), 0:2))
        SC = suspension(cofiber(degree_map(3)))              # the top of the cofiber's equivalence is a bicone: the minimal reduction is used
        @test space_homology(SC, 4) == [Z_, O_, Zm(3), O_, O_] == space_homology(SC, 4; route = :effective_homology)
        @test isempty(equivalence_failures(effective_homology(SC), 0:2))
        SP = suspension(Space(sphere(1)) × sphere(1))        # Sigma(S^1 x S^1) has H~ = Z^2 in degree 2, Z in degree 3
        @test space_homology(SP, 4) == [Z_, O_, AbelianGroup(2, Int[]), Z_, O_] == space_homology(SP, 4; route = :effective_homology)
    end
    @testset "homotopy groups of constructions" begin
        pis(r) = [d.status === :computed ? d.group : d.status for d in r.degrees]
        W = sphere(2) ∨ sphere(3)
        r1 = homotopy_groups(W, 3; verbose = false); r2 = homotopy_groups(W, 3; verbose = false, effective = :structural)
        @test pis(r1) == pis(r2) == [Z_, AbelianGroup(2, Int[])] && r1.pi1 == "trivial (construction)" && r1.counts == [1, 0, 1, 1]
        r = homotopy_groups(real_projective_space(3), 4; verbose = false)
        @test r.pi1 == "nontrivial" && all(d -> d.status === :not_computed && occursin("not trivial", d.reason), r.degrees)
        @test pis(homotopy_groups(stunted_projective_space(5, 2), 3; verbose = false)) == [O_, Zm(2)]
        @test pis(homotopy_groups(em_space(2, 2), 3; verbose = false)) == [Zm(2), O_]
        @test_throws ArgumentError homotopy_groups(em_space(2, 2), 3; verbose = false, effective = :direct)
        # Batch constructors
        @test Teocalli.Batch.load_input(Teocalli.Batch.ConstructorInput(:stunted_projective_space, 5, 2)).name == "RP^5/RP^2"
        @test Teocalli.Batch.load_input(Teocalli.Batch.ConstructorInput(:complex_projective_space, 2)).recipe == Any["complex_projective_space", 2]
    end
end
