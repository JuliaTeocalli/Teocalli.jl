# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: serre_pages: the Hopf fibration (d^2: E^2_{2,0} -> E^2_{0,1} an isomorphism, E^infinity = Z at (0,0) and (2,1)), the path-loop fibrations of S^3 and S^2 x S^2 (E^infinity = Z at
# (0,0) only), tower stages of S^2 and S^3; E^2 = H_p(B; H_q(F)) by the universal coefficient theorem from Teocalli's own homology of the base and the fibre (space_homology, stage_homology,
# loop_homology, em_homology); E^infinity against the stage homology of homotopy_groups; the bookkeeping of the pages; the same to_dict with the bypass of the bottom perturbation on and off
# and with 1 or 4 workers; the coefficient widths and the overflow path; a memory stop; the canonical form; the batch job, one per stage.
using Test
using Teocalli
using Teocalli: serre_pages, tower_fibration, path_loop_fibration, tower_base, stage_homology, sphere, Space, ×, em_space, AbelianGroup, ExecutionConfig, to_dict, canonical_json, INJECT_OVERFLOW,
    spectral_sequence_group, serre_outcome, checks_pass, space_homology, loop_homology, em_homology, homotopy_groups, tensor_group, tor_group, direct_sum, iszero_group, BYPASS
using Teocalli.Batch: Job, ConstructorInput, job_id, execute_job!, read_record

const Z0 = AbelianGroup(0, Int[])
const Z1 = AbelianGroup(1, Int[])
# H_p(B; H_q(F)) by the universal coefficient theorem: H_p(B) (x) H_q(F) + Tor(H_{p-1}(B), H_q(F))
uct(HB, HF, p, q) = direct_sum([tensor_group(HB[p + 1], HF[q + 1]), tor_group(p >= 1 ? HB[p] : Z0, HF[q + 1])])
e2_by_uct(r, HB, HF) = all(spectral_sequence_group(r, 2, p, n - p) == uct(HB, HF, p, n - p) for n in 0:r.maxdeg for p in 0:n)
nonzero_einf(r) = sort([(c.p, c.q) for c in r.einf if !iszero_group(c.group)])
jsonof(r) = canonical_json(to_dict(r))

@testset "serre_pages: the Hopf fibration and the path-loop fibrations" begin
    # K(Z,1) -> S^2<3> -> S^2, the Hopf fibration S^1 -> S^3 -> S^2 up to homotopy
    r = serre_pages(tower_fibration(sphere(2), 2), 4; verbose = false)
    @test serre_outcome(r) == "complete" && checks_pass(r) && r.pi_k == Z1 && r.converged == 3
    c = only(filter(c -> (c.p, c.q) == (2, 0), r.pages[2]))
    @test c.dr == (Z0, Z1, Z0) && c.dr_rank == 1                                        # d^2: E^2_{2,0} = Z -> E^2_{0,1} = Z is an isomorphism
    @test nonzero_einf(r) == [(0, 0), (2, 1)] && r.homology == [Z1, Z0, Z0, Z1, Z0]      # the homology of S^3
    @test e2_by_uct(r, space_homology(Space(sphere(2)), 4), [Z1, Z1, Z0, Z0, Z0])        # H_*(K(Z,1)) = H_*(S^1)
    @test length(r.checks["bookkeeping"]) == 3 && all(==("pass"), values(r.checks["bookkeeping"]))
    # Omega S^3 -> PS^3 -> S^3: E^2 = H(S^3) (x) H(Omega S^3), d^3 kills all but (0,0)
    S3 = Space(sphere(3))
    P = serre_pages(path_loop_fibration(S3), 6; verbose = false)
    @test serre_outcome(P) == "complete" && checks_pass(P) && P.checks["path_loop"] == "pass" && P.pi_k === nothing
    @test nonzero_einf(P) == [(0, 0)] && P.homology == [Z1; fill(Z0, 6)]
    @test e2_by_uct(P, space_homology(S3, 6), [d.group for d in loop_homology(S3, 6; verbose = false).degrees])
    @test only(filter(c -> (c.p, c.q) == (3, 2), P.pages[3])).dr == (Z0, Z1, Z0)        # transgression Z -> Z
    # Omega(S^2 x S^2) -> P(S^2 x S^2) -> S^2 x S^2
    X = Space(sphere(2)) × Space(sphere(2))
    Q = serre_pages(path_loop_fibration(X), 4; verbose = false)
    @test serre_outcome(Q) == "complete" && checks_pass(Q) && nonzero_einf(Q) == [(0, 0)]
    @test e2_by_uct(Q, space_homology(X, 4), [d.group for d in loop_homology(X, 4; verbose = false).degrees])
    @test_throws ArgumentError path_loop_fibration(sphere(1))
    @test_throws ArgumentError tower_fibration(sphere(2), 1)
    @test_throws ArgumentError serre_pages(tower_fibration(sphere(3), 2), 3; verbose = false)    # pi_2(S^3) = 0: no fibration at stage 2
end

@testset "serre_pages: tower stages against the tower's own homology" begin
    # K(Z,2) -> S^3<4> -> S^3: E^2 from H(S^3) and em_homology(Z, 2); E^infinity assembles to H_*(S^3<4>) of homotopy_groups (pi_4(S^3) = Z/2 = H_4)
    f = tower_fibration(sphere(3), 3)
    r = serre_pages(f, 5; verbose = false)
    @test serre_outcome(r) == "complete" && checks_pass(r) && r.pi_k == Z1
    HB = [stage_homology(tower_base(f), p) for p in 0:5]
    HF = [d.group for d in em_homology(0, 2, 5; verbose = false).degrees]
    @test e2_by_uct(r, HB, HF)
    hg = homotopy_groups(sphere(3), 4; verbose = false)
    @test r.homology[2:5] == hg.degrees[3].stage_homology && r.homology[5] == AbelianGroup(0, [2])
    @test nonzero_einf(r) == [(0, 0), (0, 4)]
    # K(Z,2) -> S^2<4> -> S^2<3>: the base is the previous stage, pi_3(S^2) = Z
    g = tower_fibration(sphere(2), 3)
    s = serre_pages(g, 5; verbose = false)
    @test serre_outcome(s) == "complete" && checks_pass(s) && s.pi_k == Z1
    @test e2_by_uct(s, [stage_homology(tower_base(g), p) for p in 0:5], HF)
    @test s.homology[2:5] == homotopy_groups(sphere(2), 4; verbose = false).degrees[3].stage_homology
    # K(Z,1) -> P -> K(Z,2): the path fibration of K(Z,2) in the K(pi,n) model
    k = serre_pages(tower_fibration(em_space(0, 2), 2), 4; verbose = false)
    @test checks_pass(k) && nonzero_einf(k) == [(0, 0)] && k.homology == [Z1; fill(Z0, 4)]
end

@testset "serre_pages: bypass, workers, widths, stops, canonical form, batch" begin
    # the bypass of the bottom perturbation does not change a page: an independent check of it
    f = tower_fibration(sphere(3), 3)
    on = serre_pages(f, 5; verbose = false)
    old = BYPASS[]; BYPASS[] = false
    off = try serre_pages(f, 5; verbose = false) finally BYPASS[] = old end
    @test jsonof(on) == jsonof(off)
    # the canonical form does not depend on the workers
    h = tower_fibration(sphere(2), 2)
    a = serre_pages(h, 4; verbose = false, exec = ExecutionConfig(workers = 1))
    b = serre_pages(h, 4; verbose = false, exec = ExecutionConfig(workers = 4))
    @test jsonof(a) == jsonof(b)
    d = to_dict(a)
    @test d["schema"] == "teocalli-serre-pages/1" && !haskey(d, "provenance") && d["fibration"]["kind"] == "tower" && d["fibration"]["k"] == 2
    @test d["fibration"]["pi_k"] == Dict("free_rank" => 1, "torsion" => Int[]) && d["pages"]["2"]["2,0"]["d"]["rank_q"] == 1 && d["einf"]["2,1"]["group"]["free_rank"] == 1
    @test to_dict(a; run = true)["schema"] == "teocalli-serre-pages-run/1"
    txt = sprint(show, MIME"text/plain"(), a)
    @test occursin("Serre spectral sequence of K(Z,1) → S^2⟨3⟩ → S^2", txt) && occursin("rank of d^2 over Q: (2,0) 1", txt) && occursin("check assembly: pass", txt)
    @test occursin("q/p", txt) && occursin("E^infinity:", txt)
    # an overflow in Int is retried in Int128 and noted; in every width each cell is :overflow and the run goes on to the end
    w = Base.ScopedValues.with(() -> serre_pages(h, 3; verbose = false), INJECT_OVERFLOW => (Int,))
    @test serre_outcome(w) == "complete" && any(c -> c.coefficients === :Int128, w.pages[1]) && w.homology == [Z1, Z0, Z0, Z1]
    o = Base.ScopedValues.with(() -> serre_pages(path_loop_fibration(sphere(3)), 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
    @test serre_outcome(o) == "overflow" && o.stop["status"] == "overflow" && count(c -> c.status === :overflow, o.einf) >= 3
    @test all(c -> c.status === :overflow || (c.status === :computed && iszero_group(c.group)), o.einf)
    # a tower stage needs H_k of its base to build the fibration: an overflow there stops the run at "build"
    t = Base.ScopedValues.with(() -> serre_pages(h, 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
    @test serre_outcome(t) == "overflow" && t.stop["at"] == "build" && isempty(t.einf) && isempty(t.pages)
    # a memory stop: the cells after it are not computed
    m = serre_pages(path_loop_fibration(Space(sphere(2)) × Space(sphere(2))), 5; verbose = false, exec = ExecutionConfig(memory = 64 * 2^20))
    @test serre_outcome(m) == "over_budget(memory)" && m.stop["limit"] == "memory" && all(isnothing, m.homology)
    @test all(c -> c.status in (:over_budget, :not_computed), Iterators.flatten((m.einf, Iterators.flatten(m.pages))))
    # the batch job: each tower stage is its own job, and equals the direct call
    mktempdir() do root
        for k in (2, 3)
            job = Job(ConstructorInput(:sphere, [2]), :serre_pages; maxdeg = 4, fibration = :tower, stage = k)
            id = job_id(job)
            @test execute_job!(root, job, id, 1, "here", ExecutionConfig()).outcome == "complete"
            @test canonical_json(read_record(root, id)["result"]) == jsonof(serre_pages(tower_fibration(sphere(2), k), 4; verbose = false))
        end
        job = Job(ConstructorInput(:sphere, [3]), :serre_pages; maxdeg = 4, fibration = :path_loop)
        @test execute_job!(root, job, job_id(job), 1, "here", ExecutionConfig()).outcome == "complete"
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [2]), :serre_pages; maxdeg = 4, fibration = :tower)
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [2]), :serre_pages; maxdeg = 4, fibration = :path_loop, stage = 2)
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [2]), :serre_pages; maxdeg = 4, fibration = :fibre)
    end
end
