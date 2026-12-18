# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: em_homology, the homology of Eilenberg-MacLane spaces K(pi, n): the low cases, the canonical form and its independence of the workers and of the factor split, stops at check points, interruption, the batch job, the readable output.
using Test
using Teocalli
using Teocalli: em_homology, Zmod, AbelianGroup, ExecutionConfig, to_dict, canonical_json, sphere, simplicial_set_chain_complex, homology_group, request_cancel!, clear_cancel!, em_moduli, group_from_cyclic
using Teocalli.Batch: Batch, homotopy_outcome, Job, ConstructorInput, job_id, execute_job!, read_record

const Z0 = AbelianGroup(0, Int[])
const Z1 = AbelianGroup(1, Int[])
groups(r) = [d.group for d in r.degrees]

@testset "em_homology: low cases" begin
    # K(Z, 1) = S^1, computed by the package's own chain complex of the circle
    C = simplicial_set_chain_complex(sphere(1))
    r = em_homology(Zmod(0), 1, 4; verbose = false)
    @test groups(r) == [homology_group(C, q) for q in 0:4] == [Z1, Z1, Z0, Z0, Z0]
    # K(Z, 2) = CP^infinity
    @test groups(em_homology(0, 2, 8; verbose = false)) == [iseven(q) ? Z1 : Z0 for q in 0:8]
    # K(Z/m, 1): Z/m in the odd degrees (the lens space limit)
    for m in (2, 3, 4)
        @test groups(em_homology(Zmod(m), 1, 7; verbose = false)) == [q == 0 ? Z1 : isodd(q) ? AbelianGroup(0, [m]) : Z0 for q in 0:7]
    end
    # K(Z/2, 2) (Eilenberg-MacLane; Serre): H_2 = Z/2, H_3 = 0, H_4 = Z/4, H_5 = Z/2, H_6 = Z/2
    @test groups(em_homology(Zmod(2), 2, 6; verbose = false)) == [Z1, Z0, AbelianGroup(0, [2]), Z0, AbelianGroup(0, [4]), AbelianGroup(0, [2]), AbelianGroup(0, [2])]
    # K(Z, 3): H_3 = Z, H_5 = Z/2, H_7 = Z/3, H_8 = Z/2 (the classical table), the others 0 up to degree 8
    @test groups(em_homology(Zmod(0), 3, 8; verbose = false)) == [Z1, Z0, Z0, Z1, Z0, AbelianGroup(0, [2]), Z0, AbelianGroup(0, [3]), AbelianGroup(0, [2])]
    # the trivial group: a point
    @test groups(em_homology(Zmod(1), 3, 4; verbose = false)) == [Z1, Z0, Z0, Z0, Z0]
    # the ways to give the group
    @test em_homology([0, 2], 2, 3; verbose = false).pi == AbelianGroup(1, [2]) == em_homology(AbelianGroup(1, [2]), 2, 3; verbose = false).pi
    @test_throws ArgumentError em_homology(Zmod(2), 0, 3)
    @test_throws ArgumentError em_homology(Zmod(2), 1, -1)
    @test_throws ArgumentError em_homology(Zmod(2), 1, 3; factors = :both)
    @test_throws ArgumentError Zmod(-3)
end

@testset "em_homology: factors of the product" begin
    @test em_moduli(group_from_cyclic(2, [2, 12]), :primary) == [0, 0, 2, 4, 3]
    @test em_moduli(group_from_cyclic(2, [2, 12]), :invariant) == [0, 0, 2, 12]
    @test em_moduli(Zmod(1)) == Int[] && em_moduli(Zmod(30)) == [2, 3, 5]
    # the splitting: both ways give the same groups (K(Z/6, 2) is K(Z/2, 2) x K(Z/3, 2))
    a = em_homology(Zmod(6), 2, 6; verbose = false, factors = :primary)
    b = em_homology(Zmod(6), 2, 6; verbose = false, factors = :invariant)
    @test a.moduli == [2, 3] && b.moduli == [6]
    @test groups(a) == groups(b)
    @test to_dict(a)["degrees"] == to_dict(b)["degrees"] && to_dict(a)["factors"] == "primary"
end

@testset "em_homology: canonical form, workers, stops" begin
    pi = AbelianGroup(1, [2])
    r1 = em_homology(pi, 2, 5; verbose = false, exec = ExecutionConfig(workers = 1))
    r2 = em_homology(pi, 2, 5; verbose = false, exec = ExecutionConfig(workers = 2))
    @test canonical_json(to_dict(r1)) == canonical_json(to_dict(r2)) == canonical_json(to_dict(em_homology(pi, 2, 5; verbose = false)))
    @test to_dict(r1)["schema"] == "teocalli-em-homology/1" && !haskey(to_dict(r1), "provenance") && !occursin("seconds", canonical_json(to_dict(r1)))
    run = to_dict(r1; run = true)
    @test run["schema"] == "teocalli-em-homology-run/1" && run["provenance"]["memory_measure"] == Teocalli.memory_measure() && run["degrees"]["2"]["cost"]["peak_rss_bytes"] > 0
    @test run["degrees"]["2"]["group"] == Dict("free_rank" => 1, "torsion" => [2])
    # a memory stop is at a check point: the degrees from there on are not computed, the status says why
    r = em_homology(Zmod(0), 3, 8; verbose = false, exec = ExecutionConfig(memory = 64 * 2^20))
    stop = findfirst(d -> d.status !== :computed, r.degrees)
    @test stop !== nothing && r.degrees[stop].status === :over_budget && r.degrees[stop].limit === :memory && occursin("resident", r.degrees[stop].reason)
    @test all(d -> d.status === :not_computed, r.degrees[stop + 1:end]) && homotopy_outcome(r) == "over_budget(memory)"
    @test occursin("ExecutionConfig(memory = ", sprint(show, MIME"text/plain"(), r))
    # a cancellation keeps the degrees before it
    seen = Int[]
    r = em_homology(Zmod(3), 2, 8; verbose = false, on_degree = d -> (push!(seen, d.q); d.q == 2 && request_cancel!()))
    clear_cancel!()
    @test [d.status for d in r.degrees[1:3]] == [:computed, :computed, :computed] && all(d -> d.status === :interrupted, r.degrees[4:end]) && seen == 0:8
    @test homotopy_outcome(r) == "interrupted"
    # the identity checks of the effective homology
    r = em_homology(Zmod(2), 2, 3; verbose = false, identities = :all)
    @test all(d -> d.checks["effective_homology_identities"]["verdict"] == "pass", r.degrees) && r.degrees[1].checks["effective_homology_identities"]["degrees"] == [0, 1] && r.degrees[3].checks["effective_homology_identities"]["degrees"] == [3, 3]
    r = em_homology(Zmod(2), 2, 3; verbose = false, identities = :sampled, identity_sample = 5)
    @test all(d -> d.checks["effective_homology_identities"]["verdict"] == "pass" && d.checks["effective_homology_identities"]["mode"] == "sampled", r.degrees)
    @test canonical_json(to_dict(r)) == canonical_json(to_dict(em_homology(Zmod(2), 2, 3; verbose = false, identities = :sampled, identity_sample = 5)))
end

@testset "em_homology: readable output" begin
    r = em_homology(AbelianGroup(1, [2]), 2, 3; verbose = false)
    txt = sprint(show, MIME"text/plain"(), r)
    @test occursin("H_*(K(Z ⊕ Z/2, 2); Z), degrees 0..3", txt) && occursin("H_2 = Z ⊕ Z/2", txt) && occursin("H_1 = 0", txt)
    @test occursin("K(Z + Z/2, 2)", sprint(show, r)) && sprint(show, r.degrees[3]) == "H_2 = Z + Z/2"
    io = IOBuffer(); Teocalli.PROGRESS_DELAY[] = 0.0
    try
        em_homology(Zmod(2), 1, 2; progress_io = io)
    finally
        Teocalli.PROGRESS_DELAY[] = 2.0
    end
    @test occursin("computing H_1 of K(Z/2, 1)", String(take!(io)))
end

@testset "em_homology: a batch job equals the direct call" begin
    mktempdir() do root
        pi = AbelianGroup(1, [2, 6])
        job = Job(ConstructorInput(:abelian_group, [1, 2, 6]), :em_homology; n = 2, maxdeg = 4)
        @test job_id(job) != job_id(Job(ConstructorInput(:abelian_group, [1, 2, 6]), :em_homology; n = 2, maxdeg = 4, factors = :invariant))
        id = job_id(job)
        out = execute_job!(root, job, id, 1, "here", ExecutionConfig())
        @test out.outcome == "complete"
        rec = read_record(root, id)
        @test canonical_json(rec["result"]) == canonical_json(to_dict(em_homology(pi, 2, 4; verbose = false)))
        @test rec["attempts"][1]["parts"] == ["0", "1", "2", "3", "4"] && rec["attempts"][1]["memory_measure"] == Teocalli.memory_measure()
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [2]), :em_homology; n = 2, maxdeg = 3)       # the input is a group
        @test_throws ArgumentError Job(ConstructorInput(:abelian_group, [1]), :homotopy_groups; n = 3)          # and not a space
        @test_throws ArgumentError Job(ConstructorInput(:abelian_group, [1]), :em_homology; n = 2)            # maxdeg is required
    end
end
