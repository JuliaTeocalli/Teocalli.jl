# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: universal covers. Constructed complexes (test/cover_helpers.jl): RP^n, lens spaces, presentation complexes of Z/p, S_3 and Q_8; the certificates, the Euler
# characteristic of the cover, its homology, the deck transformations, the stops (infinite, coset limit, time), the canonical form.
using Test
using Teocalli
using Teocalli: homotopy_groups, homotopy_group, sphere, Space, point_space, universal_cover, deck_transformations, deck_action_check, DeckActionCheck, face_counts, facet_space, space_homology, to_dict, canonical_json, AbelianGroup, ExecutionConfig, UniversalCover
using Teocalli.Pi1: check_coset_table
using Teocalli.Batch: Job, FacetInput, job_id, execute_job!, read_record
isdefined(@__MODULE__, :rp_facets) || include("cover_helpers.jl")

@testset "universal covers" begin
    @testset "the constructed complexes" begin
        @test length(rp_facets(2)) == 24 && chi(rp_facets(2)) == 1                              # RP^2: chi = 1
        @test chi(rp_facets(3)) == 0 && chi(lens_facets(3, 1)) == 0 && chi(lens_facets(5, 2)) == 0
        @test chi(presentation_facets([[1, 1, 1]])) == 1                                         # <x | x^3>: 1 - 1 + 1
        @test chi(presentation_facets([[1, 1], [2, 2], [1, 2, 1, 2, 1, 2]])) == 2              # 1 - 2 + 3
        @test chi(sphere_facets(2)) == 2 && chi(cycle_facets(5)) == 0
        @test homology_of(rp_facets(2), 2) == [Z1, AbelianGroup(0, [2]), Z0]                  # H_*(RP^2)
    end

    @testset "covers of RP^n and the lens spaces are spheres" begin
        for (name, fs, N, n) in [("RP^2", rp_facets(2), 2, 2), ("RP^3", rp_facets(3), 2, 3), ("L(2,1)", lens_facets(2, 1), 2, 3), ("L(3,1)", lens_facets(3, 1), 3, 3),
                                 ("L(4,1)", lens_facets(4, 1), 4, 3), ("L(5,2)", lens_facets(5, 2), 5, 3)]
            U = universal_cover(fs)
            @test U.status === :finite && U.order == N
            @test U.table_certificate.ok && U.table_certificate.regular === true && U.table_certificate.order == N
            @test U.lift_certificate.ok && U.lift_certificate.relators && U.lift_certificate.transitive
            @test U.gate.outcome === :trivial && length(U.gate.components) == 1 && U.deck_ok === true
            @test face_counts(U.cover_facets) == N .* face_counts(fs) && chi(U.cover_facets) == N * chi(fs)
            sphere_h = [i == 0 || i == n ? Z1 : Z0 for i in 0:n]
            @test homology_of(U.cover_facets, n) == sphere_h                                     # the cover has the homology of S^n (pi_n of RP^n = pi_n of S^n)
        end
    end

    @testset "presentation complexes: the order, the Euler characteristic, the homology of the cover" begin
        for (name, rels, N) in [("Z/2", [[1, 1]], 2), ("Z/3", [[1, 1, 1]], 3), ("Z/5", [[1, 1, 1, 1, 1]], 5), ("S3", [[1, 1], [2, 2], [1, 2, 1, 2, 1, 2]], 6), ("Q8", [[1, 1, -2, -2], [2, 1, -2, 1]], 8)]
            fs = presentation_facets(rels)
            U = universal_cover(fs)
            @test U.status === :finite && U.order == N && U.table_certificate.ok && U.lift_certificate.ok && U.gate.outcome === :trivial && U.deck_ok === true
            @test chi(U.cover_facets) == N * chi(fs)
            r = N * chi(fs) - 1                                                                  # a simply connected 2-complex with H_2 free of rank r is a wedge of r 2-spheres
            Hc = homology_of(U.cover_facets, 2)
            @test Hc == [Z1, Z0, AbelianGroup(r, Int[])]
        end
    end

    @testset "the trivial group" begin
        fs = sphere_facets(2)
        U = universal_cover(fs)
        @test U.status === :trivial && U.order == 1 && U.cover_facets == fs && U.gate.outcome === :trivial
        # a presentation that the Tietze moves do not empty but whose group is trivial: <a, b | a^b = a^2, b^a = b^2>; the cover is the complex itself
        h = universal_cover(presentation_facets([[-2, 1, 2, -1, -1], [-1, 2, 1, -2, -2]]))
        @test h.status in (:trivial, :undecided) && h.enumeration.order == 1 && h.gate.outcome === (h.status === :trivial ? :trivial : :unknown)
    end

    @testset "stops" begin
        @test universal_cover(cycle_facets(5)).status === :infinite                                # Z
        @test universal_cover(presentation_facets([[1, 2, -1, -2]])).status === :infinite          # Z^2
        @test universal_cover(presentation_facets([Int[]], 2)).status === :infinite                # a free group on two generators: no relator, only the loops
        u = universal_cover(presentation_facets([[1, 1], [2, 2, 2]]); coset_limit = 300)          # Z/2 * Z/3, infinite with a finite abelianization
        @test u.status === :over_coset_limit && u.order === nothing && occursin("coset_limit = 300", u.reason) && isempty(u.cover_facets) && u.enumeration.status === :over_limit
        @test universal_cover(rp_facets(2); coset_limit = 1).status === :over_coset_limit
        @test universal_cover(rp_facets(2); exec = ExecutionConfig(coset_limit = 1)).status === :over_coset_limit
        @test universal_cover(rp_facets(2); coset_limit = 1, exec = ExecutionConfig(coset_limit = 100)).status === :over_coset_limit      # the keyword wins
        @test_throws ArgumentError universal_cover([[1, 2, 3], [4, 5, 6]])                         # two components
        @test_throws ArgumentError universal_cover(Vector{Int}[])
        @test_throws ArgumentError ExecutionConfig(coset_limit = 0)
    end

    @testset "deck transformations" begin
        fs = presentation_facets([[1, 1, -2, -2], [2, 1, -2, 1]])                                   # Q_8
        U = universal_cover(fs)
        D = deck_transformations(U)
        set = Set(U.cover_facets)
        @test length(D) == 8 && D[1] == collect(1:length(U.vertices) * 8) && length(unique(D)) == 8
        @test all(t -> all(f -> sort([t[v] for v in f]) in set, U.cover_facets), D)             # each one is an automorphism of the cover
        @test all(t -> all(c -> t[c] != c, 1:length(t)), D[2:end])                               # and has no fixed vertex
        closed = Set(D)
        @test all(s -> all(t -> [t[s[v]] for v in eachindex(s)] in closed, D), D[1:3])           # closed under composition (a group of order 8)
        @test deck_transformations(universal_cover(sphere_facets(2))) == [collect(1:6)]
        @test_throws ArgumentError deck_transformations(universal_cover(cycle_facets(5)))
    end

    @testset "spaces, canonical form, display" begin
        S = facet_space(rp_facets(2))
        @test universal_cover(S).order == 2
        @test_throws ArgumentError universal_cover(Teocalli.Space(Teocalli.sphere(2)))            # a space built by a construction has no facets
        @test_throws ArgumentError universal_cover(3)
        U = universal_cover(rp_facets(3))
        d = to_dict(U)
        @test d["schema"] == "teocalli-universal-cover/1" && d["status"] == "finite" && d["order"] == 2 && d["gate_on_cover"] == "trivial" && d["deck_ok"] === true
        @test d["cover_simplices"] == 2 .* d["base_simplices"] && d["table_certificate"]["ok"] === true && d["lift_certificate"]["ok"] === true
        @test canonical_json(d) == canonical_json(to_dict(universal_cover(rp_facets(3))))       # identical for identical inputs
        @test !haskey(d, "seconds") && haskey(to_dict(U; run = true), "seconds")
        shown = sprint(show, MIME"text/plain"(), U)
        @test occursin("pi_1 has order 2", shown) && occursin("gate on the cover trivial", shown)
        @test occursin("over_coset_limit", sprint(show, MIME"text/plain"(), universal_cover(rp_facets(2); coset_limit = 1)))
        @test ExecutionConfig(to_dict(ExecutionConfig(coset_limit = 7, cover_limit = 9))).cover_limit == 9
    end

    @testset "the action of the deck group on H_*(cover; Q)" begin
        # (rank of H_i of the cover, rank of H_i of X, Lefschetz numbers L(t))
        for (name, fs, N, bc, bb, L1) in [("RP^2", rp_facets(2), 2, [1, 0, 1], [1, 0, 0], 2), ("RP^3", rp_facets(3), 2, [1, 0, 0, 1], [1, 0, 0, 1], 0),
                                          ("Z/3", presentation_facets([[1, 1, 1]]), 3, [1, 0, 2], [1, 0, 0], 3), ("Z/5", presentation_facets([[1, 1, 1, 1, 1]]), 5, [1, 0, 4], [1, 0, 0], 5),
                                          ("S3", presentation_facets([[1, 1], [2, 2], [1, 2, 1, 2, 1, 2]]), 6, [1, 0, 11], [1, 0, 1], 12),
                                          ("Q8", presentation_facets([[1, 1, -2, -2], [2, 1, -2, 1]]), 8, [1, 0, 7], [1, 0, 0], 8)]
            c = deck_action_check(universal_cover(fs))
            @test c.ok && c.checked && c.order == N && isempty(c.failures) && c.fixed_simplices == 0
            @test c.cover_betti == bc == c.traces[1] && c.base_betti == bb == c.invariant_ranks
            @test c.lefschetz[1] == L1 == N * chi(fs) && all(==(0), c.lefschetz[2:end])                  # L(1) = chi(cover) = |G| chi(X); L(t) = 0 for t != 1
            @test all(i -> sum(x[i] for x in c.traces) % N == 0, 1:length(bc))                                 # the sum of the traces over the group is divisible by |G|
        end
        U = universal_cover(rp_facets(2))
        @test !deck_action_check(U; max_simplices = 10).checked && deck_action_check(U; max_simplices = 10).ok
        @test occursin("not checked", sprint(show, MIME"text/plain"(), deck_action_check(U; max_simplices = 10)))
        @test occursin("order 2: ok", sprint(show, MIME"text/plain"(), deck_action_check(U)))
        # a cover paired with the wrong complex fails: the invariants (ranks [1, 0, 0]) are not the ranks of the sphere
        wrong = UniversalCover((f === :facets ? sphere_facets(2) : getfield(U, f) for f in fieldnames(UniversalCover))...)
        bad = deck_action_check(wrong)
        @test !bad.ok && any(occursin("invariants", f) for f in bad.failures)
        @test_throws ArgumentError deck_action_check(universal_cover(cycle_facets(5)))
        @test deck_action_check(universal_cover(sphere_facets(2))).ok                                  # the trivial group
    end

    @testset "the time limit bounds every step" begin
        # exec.seconds is a deadline of the whole call: the presentation, the Tietze simplification, the enumeration and the gate on the cover stop at it
        fs = rp_facets(3)
        past = time() - 1
        @test_throws Teocalli.Pi1.DeadlineExceeded Teocalli.Pi1.edge_path_presentations(fs; deadline = past)
        c = Teocalli.Pi1.edge_path_presentations(fs)[1]
        @test_throws Teocalli.Pi1.DeadlineExceeded Teocalli.Pi1.simplified_component(c; deadline = past)
        @test_throws Teocalli.Pi1.DeadlineExceeded Teocalli.Pi1.simplify!(copy(c.presentation); deadline = past)
        @test_throws Teocalli.Pi1.DeadlineExceeded Teocalli.Pi1.pi1_gate(fs; deadline = past)
        @test sprint(showerror, Teocalli.Pi1.DeadlineExceeded("x")) == "DeadlineExceeded: the time limit passed in x"
        U = universal_cover(fs; exec = ExecutionConfig(seconds = 1e-9))
        @test U.status === :over_budget && occursin("exec.seconds", U.reason) && U.order === nothing && isempty(U.cover_facets)
        @test universal_cover(fs; exec = ExecutionConfig(seconds = 600)).status === :finite              # the limit costs nothing when it is not reached
        # through homotopy_groups: every degree is not_computed, with the reason
        r = homotopy_groups(fs, 3; exec = ExecutionConfig(seconds = 1e-9), verbose = false)
        @test all(d -> d.status === :not_computed, r.degrees) && r.method["cover_status"] == "over_budget"
    end
end
