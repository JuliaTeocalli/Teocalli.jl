# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: loop_homology and loop_space(::Space): H_*(Omega S^n), Hurewicz, the loop space of a loop space, refusals, the canonical form and its independence of the workers, stops at
# check points, interruption, the overflow path of the coefficient widths, the batch job, the readable output; and the pinned bytes of em_homology through the shared degree loop.
using Test
using Teocalli
using Teocalli: loop_homology, loop_space, Space, sphere, moore, ×, AbelianGroup, ExecutionConfig, to_dict, canonical_json, request_cancel!, clear_cancel!, INJECT_OVERFLOW,
    simplicial_set_chain_complex, homology_group, em_homology, Zmod, pi1_status, sphere_wedge, with_budget, ResourceBudget, OverBudget, cobar_words, loop_space_equivalence,
    loop_space_effective_homology, is_effective, effective_homology, complex_projective_space
using Teocalli.Batch: homotopy_outcome, Job, ConstructorInput, job_id, execute_job!, read_record

const Z0 = AbelianGroup(0, Int[])
const Z1 = AbelianGroup(1, Int[])
groups(r) = [d.group for d in r.degrees]

@testset "loop_homology: spheres, Hurewicz, double loops" begin
    # H_*(Omega S^n) = Z in the multiples of n - 1 (Bott-Samelson for S^n = Sigma S^(n-1))
    for n in 2:5
        @test groups(loop_homology(sphere(n), 8; verbose = false)) == [q % (n - 1) == 0 ? Z1 : Z0 for q in 0:8]
    end
    # Hurewicz: H_1(Omega X) = pi_2(X) = H_2(X) for a simply connected X
    for X in (sphere(2), (Space(sphere(2)) × Space(sphere(2))), moore(2, 2), sphere_wedge(2, 2))
        @test homology_group(loop_homology(X, 1; verbose = false), 1) == homology_group(X isa Space ? X.chains : simplicial_set_chain_complex(X), 2)
    end
    # Omega M(Z/2, 2): H_1 = Z/2 (Hurewicz), H_2 = Z/2
    @test groups(loop_homology(moore(2, 2), 2; verbose = false)) == [Z1, AbelianGroup(0, [2]), AbelianGroup(0, [2])]
    # Omega^2 S^3: Z, Z, Z/2, Z/2, Z/6 (F. Cohen, The homology of iterated loop spaces, LNM 533, III)
    L = loop_space(Space(sphere(3)))
    @test pi1_status(L) === :trivial && L.structural && occursin("ΩS^3", L.name)
    @test groups(loop_homology(L, 4; verbose = false)) == [Z1, Z1, AbelianGroup(0, [2]), AbelianGroup(0, [2]), AbelianGroup(0, [6])]
    @test groups(loop_homology(loop_space(Space(sphere(4))), 3; verbose = false)) == [Z1, Z0, Z1, Z0]                  # Omega^2 S^4 = Omega S^3 x Omega^2 S^7
    @test groups(loop_homology(loop_space(Space(sphere(4)); n = 2), 2; verbose = false))[1:2] == [Z1, Z1]                 # Omega^3 S^4: H_1 = pi_4(S^4) = Z (Hurewicz)
    @test pi1_status(loop_space(Space(sphere(2)))) === :nontrivial                                                # pi_1(Omega S^2) = pi_2(S^2) = Z
    @test_throws ArgumentError loop_homology(loop_space(Space(sphere(2))), 2)                                       # Omega S^2 is not simply connected
end

@testset "loop_homology: refusals" begin
    @test_throws ArgumentError loop_homology(sphere(1), 3)                       # a 1-simplex
    @test_throws ArgumentError loop_homology(sphere(3), -1)
    @test_throws ArgumentError loop_homology(sphere(3), 2; identities = :some)
    msg = try loop_homology(sphere(1), 2); "" catch e; sprint(showerror, e) end
    @test occursin("not 1-reduced", msg)
end

@testset "loop_homology: canonical form, workers, stops" begin
    X = (Space(sphere(2)) × Space(sphere(2)))
    r1 = loop_homology(X, 4; verbose = false, exec = ExecutionConfig(workers = 1))
    r4 = loop_homology(X, 4; verbose = false, exec = ExecutionConfig(workers = 4))
    @test canonical_json(to_dict(r1)) == canonical_json(to_dict(r4)) == canonical_json(to_dict(loop_homology(X, 4; verbose = false)))
    d = to_dict(r1)
    @test d["schema"] == "teocalli-loop-homology/1" && !haskey(d, "provenance") && !occursin("seconds", canonical_json(d)) && d["recipe"] == X.recipe
    run = to_dict(r1; run = true)
    @test run["schema"] == "teocalli-loop-homology-run/1" && run["degrees"]["2"]["cost"]["peak_rss_bytes"] > 0 && haskey(run, "provenance")
    # Omega(S^2 x S^2) = Omega S^2 x Omega S^2: H_1 = Z^2, H_2 = Z^3 (Kunneth)
    @test groups(r1)[2:3] == [AbelianGroup(2, Int[]), AbelianGroup(3, Int[])]
    # a memory stop is at a check point: the degrees from there on are not computed
    r = loop_homology(sphere(3), 30; verbose = false, exec = ExecutionConfig(memory = 64 * 2^20))
    stop = findfirst(dg -> dg.status !== :computed, r.degrees)
    @test stop !== nothing && r.degrees[stop].status === :over_budget && r.degrees[stop].limit === :memory
    @test all(dg -> dg.status === :not_computed, r.degrees[stop + 1:end]) && homotopy_outcome(r) == "over_budget(memory)"
    @test occursin("ExecutionConfig(memory = ", sprint(show, MIME"text/plain"(), r))
    # a cancellation keeps the degrees before it
    seen = Int[]
    r = loop_homology(sphere(3), 6; verbose = false, on_degree = dg -> (push!(seen, dg.q); dg.q == 2 && request_cancel!()))
    clear_cancel!()
    @test all(dg -> dg.status === :computed, r.degrees[1:3]) && all(dg -> dg.status === :interrupted, r.degrees[4:end]) && seen == 0:6 && homotopy_outcome(r) == "interrupted"
    # an overflow in Int is retried wider and noted; an overflow in every width is the status :overflow
    r = Base.ScopedValues.with(() -> loop_homology(sphere(3), 3; verbose = false), INJECT_OVERFLOW => (Int,))
    @test groups(r) == [Z1, Z0, Z1, Z0] && any(dg -> dg.coefficients === :Int128, r.degrees)
    r = Base.ScopedValues.with(() -> loop_homology(sphere(3), 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
    stop = findfirst(dg -> dg.status !== :computed, r.degrees)
    @test stop !== nothing && r.degrees[stop].status === :overflow && homotopy_outcome(r) == "overflow"
    # the identity checks of the effective homology of the loop group
    r = loop_homology(sphere(3), 3; verbose = false, identities = :sampled, identity_sample = 5)
    @test all(dg -> dg.checks["effective_homology_identities"]["verdict"] == "pass", r.degrees)
end

@testset "loop_homology: readable output, batch" begin
    r = loop_homology(sphere(3), 2; verbose = false)
    txt = sprint(show, MIME"text/plain"(), r)
    @test occursin("H_*(Ω S^3; Z), degrees 0..2", txt) && occursin("H_2 = Z", txt) && occursin("H_1 = 0", txt)
    @test occursin("Ω S^3", sprint(show, r))
    mktempdir() do root
        job = Job(ConstructorInput(:sphere, [3]), :loop_homology; maxdeg = 4)
        id = job_id(job)
        out = execute_job!(root, job, id, 1, "here", ExecutionConfig())
        @test out.outcome == "complete"
        rec = read_record(root, id)
        @test canonical_json(rec["result"]) == canonical_json(to_dict(loop_homology(sphere(3), 4; verbose = false)))
        @test rec["attempts"][1]["parts"] == ["0", "1", "2", "3", "4"]
        @test_throws ArgumentError Job(ConstructorInput(:abelian_group, [1]), :loop_homology; maxdeg = 3)
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [3]), :loop_homology; maxdeg = 3, model = :contractible)
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [3]), :loop_homology)
    end
end

@testset "em_homology: canonical bytes unchanged by the shared degree loop" begin
    # sha256 of canonical_json(to_dict(...)), pinned: the degree loop em_homology shares with loop_homology (homology_degree_loop) must not change a byte
    h(pi, n, d) = bytes2hex(Teocalli.SHA.sha256(canonical_json(to_dict(em_homology(pi, n, d; verbose = false)))))
    @test h(Zmod(2), 2, 6) == "0b9356390aa10c196ec2d162e246226d89919470d882fcb016d1c5400936f9aa"
    @test h(Zmod(0), 3, 8) == "1c2fb5b341def0161ad922779638569d7ae20ee3b180059c1f0fe0effdc3c895"
    @test h([0, 2], 2, 4) == "d57a9665b0a5ac5e46270f112f4f118dddc9096d86389b445233f9fa166d9c37"
    @test h(Zmod(1), 3, 3) == "451baf513153ad35ac02c9b372858534ef9502966eccd76e92e12c9a0b11ddb5"
end

@testset "the cobar of the loop-space equivalence is locally effective; its basis is a check point" begin
    # the basis of Cobar(C(X)) is large (28.3 million words in degree 6 for the contractible model of CP^2), so Cobar(C(X)) is locally effective (filled on
    # demand) and is not enumerated by the differential of the right bottom; the enumeration itself, where it still runs, stops at a check point.
    W = simplicial_set_chain_complex(sphere_wedge(2, 2))
    e = try
        with_budget(ResourceBudget(rss = 2^20, rss_fraction = 1.0)) do
            cobar_words(W, 24)                                 # 2^24 words
        end
        nothing
    catch ex
        ex
    end
    @test e isa OverBudget && e.limit == :memory && occursin("the basis of degree 24 of the cobar construction", e.what)
    @test length(cobar_words(W, 5)) == 32                     # unchanged outside a budget
    X = complex_projective_space(2).set
    d = loop_space_equivalence(X)
    @test !is_effective(d.B)
    @test is_effective(loop_space_equivalence(X; cobar_basis = true).B)
    E = effective_homology(complex_projective_space(2); route = :minimal)
    g(; kw...) = (L = loop_space_effective_homology(X, E; kw...); [homology_group(L.right_complex, q) for q in 0:4])
    @test g() == g(cobar_basis = true) == [Z1, Z1, Z0, Z0, Z1]
    # without the enumerated basis, degree 6 stays within 3 GiB above the present resident size (the suite's process is
    # already several GiB resident from the testsets before)
    lim = round(Int, (Teocalli.current_rss() + 3 * 2^30) / 0.85)
    r = loop_homology(complex_projective_space(2), 6; exec = ExecutionConfig(memory = lim), verbose = false)
    @test all(d -> d.status === :computed, r.degrees)
    @test groups(r) == [q in (0, 1, 4, 5) ? Z1 : Z0 for q in 0:6]
end
