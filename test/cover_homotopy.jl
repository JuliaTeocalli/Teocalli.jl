# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: homotopy_groups through the universal cover and through the wedge of 2-spheres, the stops (infinite, coset limit, cover limit, disconnected), the Batch jobs `universal_cover`
# and `via`; the n-ary wedge and product. Constructed complexes: test/cover_helpers.jl.
using Test
using Teocalli
using Teocalli: homotopy_groups, homotopy_group, sphere, universal_cover, to_dict, canonical_json, AbelianGroup, ExecutionConfig, facet_space
using Teocalli.Batch: Job, FacetInput, job_id, execute_job!, read_record
isdefined(@__MODULE__, :rp_facets) || include("cover_helpers.jl")

@testset "universal covers in the tower and in batch jobs" begin
    @testset "homotopy_groups through the cover" begin
        groups(r, ks) = [homotopy_group(r, k) for k in ks]
        # RP^2: pi_k(RP^2) = pi_k(S^2) for k >= 2
        r = homotopy_groups(rp_facets(2), 4; verbose = false)
        s2 = homotopy_groups(sphere(2), 4; verbose = false)
        @test groups(r, 2:4) == groups(s2, 2:4) && groups(r, 2:4) == [Z1, Z1, AbelianGroup(0, [2])]
        @test r.pi1 == "nontrivial" && r.method["route"] == "universal_cover" && r.method["cover"]["order"] == 2 && r.method["cover"]["gate_on_cover"] == "trivial"
        @test occursin("via the universal cover (pi_1 of order 2", sprint(show, MIME"text/plain"(), r))
        d = to_dict(r)
        @test d["method"]["cover"]["status"] == "finite" && d["pi1"] == "nontrivial" && canonical_json(d) == canonical_json(to_dict(homotopy_groups(rp_facets(2), 4; verbose = false)))
        # a simply connected input: no method, the output has no "method" entry
        t = homotopy_groups(sphere_facets(2), 3; verbose = false)
        @test isempty(t.method) && !haskey(to_dict(t), "method") && t.pi1 == "trivial" && groups(t, 2:3) == [Z1, Z1]
        # the lens space L(2,1) = RP^3, and the cover of order 3 of a 2-complex against the wedge of two 2-spheres
        @test groups(homotopy_groups(lens_facets(2, 1), 4; verbose = false), 2:4) == [Z0, Z1, AbelianGroup(0, [2])]
        z3 = presentation_facets([[1, 1, 1]])
        c = homotopy_groups(z3, 3; verbose = false)
        w = homotopy_groups(z3, 3; verbose = false, via = :wedge)
        @test groups(c, 2:3) == groups(w, 2:3) == [AbelianGroup(2, Int[]), AbelianGroup(3, Int[])]
        @test w.method["route"] == "wedge" && w.method["wedge_rank"] == 2 && occursin("Hurewicz", w.method["theorem"]) && w.method["cover"]["order"] == 3
        @test occursin("via a wedge of 2 2-spheres", sprint(show, MIME"text/plain"(), w)) && w.pi1 == "nontrivial"
        sp = homotopy_groups(sphere_facets(2), 3; verbose = false, via = :wedge)                    # a simply connected 2-complex: r = chi - 1 = 1
        @test sp.method["wedge_rank"] == 1 && groups(sp, 2:3) == [Z1, Z1] && sp.pi1 == "trivial"
        @test_throws ArgumentError homotopy_groups(lens_facets(2, 1), 3; verbose = false, via = :wedge)        # dimension 3
        @test_throws ArgumentError homotopy_groups(rp_facets(2), 3; verbose = false, via = :both)
        # the stops give every degree not_computed, with the reason and the method
        stops = [("infinite", homotopy_groups(cycle_facets(5), 3; verbose = false), "free rank"),
                 ("over_coset_limit", homotopy_groups(presentation_facets([[1, 1], [2, 2, 2]]), 3; verbose = false, exec = ExecutionConfig(coset_limit = 300)), "coset_limit = 300"),
                 ("over_cover_limit", homotopy_groups(rp_facets(2), 3; verbose = false, exec = ExecutionConfig(cover_limit = 10)), "cover_limit = 10"),
                 ("disconnected", homotopy_groups([[1, 2, 3], [4, 5], [5, 6], [4, 6]], 3; verbose = false), "connected components")]
        for (status, res, word) in stops
            @test all(d -> d.status === :not_computed && occursin(word, d.reason) && occursin("pi_1 gate", d.reason), res.degrees) && res.method["cover_status"] == status
            @test res.pi1 == "nontrivial" && occursin("universal cover", sprint(show, MIME"text/plain"(), res))
        end
        @test_throws ArgumentError homotopy_groups(rp_facets(2), 1; verbose = false)
        # a space given by facets takes the same road; one without facets says so
        @test groups(homotopy_groups(facet_space(rp_facets(2)), 3; verbose = false), 2:3) == [Z1, Z1]
        e = homotopy_groups(Teocalli.real_projective_space(2), 3; verbose = false)
        @test all(d -> d.status === :not_computed && occursin("given by facets", d.reason), e.degrees)
    end

    @testset "batch jobs: universal_cover and via" begin
        mktempdir() do root
            path = joinpath(root, "rp2.txt")
            write(path, join((join(f, ",") for f in rp_facets(2)), "\n") * "\n")
            input = FacetInput(path)
            fs = Teocalli.read_facets(path)
            job = Job(input, :universal_cover)
            @test execute_job!(root, job, job_id(job), 1, "here", ExecutionConfig()).outcome == "complete"
            @test canonical_json(read_record(root, job_id(job))["result"]) == canonical_json(to_dict(universal_cover(fs)))
            for via in (:cover, :wedge)
                hj = Job(input, :homotopy_groups; n = 3, via)
                @test execute_job!(root, hj, job_id(hj), 1, "here", ExecutionConfig()).outcome == "complete"
                @test canonical_json(read_record(root, job_id(hj))["result"]) ==
                      canonical_json(to_dict(homotopy_groups(fs, 3; via, name = input.name, facets_sha256 = input.sha256, verbose = false)))
            end
            @test_throws ArgumentError Job(Teocalli.Batch.ConstructorInput(:sphere, 3), :homotopy_groups; n = 3, via = :cover)
            @test_throws ArgumentError Job(input, :homotopy_groups; n = 3, via = :both)
            @test_throws ArgumentError Job(Teocalli.Batch.ConstructorInput(:sphere, 3), :universal_cover)
        end
    end

    @testset "n-ary wedge and product are balanced trees and compile in seconds" begin
        # a left fold of k factors has a type of depth k, whose compilation takes minutes for a few dozen wedge factors or a handful of product factors
        S2 = Teocalli.Space(Teocalli.sphere(2)); Z = Teocalli.AbelianGroup(0, Int[])
        @test Teocalli.wedge(S2) === S2 && Teocalli.product(S2) === S2
        for r in (2, 5, 8)
            H = Teocalli.space_homology(Teocalli.wedge(fill(S2, r)...), 3)
            @test H[3] == Teocalli.AbelianGroup(r, Int[]) && H[2] == Z && H[4] == Z
        end
        t62 = @elapsed (H62 = Teocalli.space_homology(Teocalli.wedge(fill(S2, 62)...), 2))
        @test H62[3] == Teocalli.AbelianGroup(62, Int[]) && t62 < 30
        t6 = @elapsed (H6 = Teocalli.space_homology(Teocalli.product(fill(S2, 6)...), 2))
        @test H6[3] == Teocalli.AbelianGroup(6, Int[]) && t6 < 30
        @test_throws ArgumentError Teocalli.wedge()
        @test_throws ArgumentError Teocalli.product()
    end
end
