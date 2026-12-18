# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the Whitehead tower driver: groups, both routes, the budget, the gate, the record fields, the identity checks of the stages.
using Test
using JSON3
using Teocalli
using Teocalli: AbelianGroup, sphere, cartesian_product, input_model, homotopy_groups, homotopy_group, homotopy_dict, ResourceBudget, HomotopyResult, HomotopyDegree

Zh(r) = AbelianGroup(r, Int[])
Th(t...) = AbelianGroup(0, collect(Int, t))

@testset "homotopy_groups" begin
    @testset "S^3: pi_2..pi_5 = 0, Z, Z/2, Z/2, both routes" begin
        X = sphere(3)
        seen = HomotopyDegree[]
        r = homotopy_groups(X, 5; on_degree = d -> push!(seen, d))
        @test r isa HomotopyResult && r.route === :product && r.n == 5 && length(r.degrees) == 4 && seen == r.degrees
        @test [homotopy_group(r, k) for k in 2:5] == [Zh(0), Zh(1), Th(2), Th(2)]
        @test all(d.status === :computed for d in r.degrees)
        @test [d.stage for d in r.degrees] == [1, 1, 2, 3]            # the kill of degree k - 1 belongs to degree k
        @test r.degrees[4].stage_homology == [Zh(0), Zh(0), Zh(0), Zh(0), Th(2)]
        @test r.degrees[3].homology.degree == 4 && length(r.degrees[3].homology.cocycles) == 1
        @test all(d.cumulative_seconds >= d.seconds >= 0 for d in r.degrees) && issorted([d.cumulative_seconds for d in r.degrees])
        s = homotopy_groups(X, 5; route = :summand)
        @test [homotopy_group(s, k) for k in 2:5] == [homotopy_group(r, k) for k in 2:5]
        @test_throws ArgumentError homotopy_group(r, 6)
        @test_throws ArgumentError homotopy_groups(X, 1)
        @test_throws ArgumentError homotopy_groups(X, 3; route = :other)
    end

    @testset "S^2 x S^2: pi_2 = Z^2, pi_3 = Z^2; the routes agree, one stage against two" begin
        B = cartesian_product(sphere(2), sphere(2))
        r = homotopy_groups(B, 3; top = 4); s = homotopy_groups(B, 3; top = 4, route = :summand)
        @test [homotopy_group(r, k) for k in 2:3] == [Zh(2), Zh(2)] == [homotopy_group(s, k) for k in 2:3]
        @test r.degrees[2].stage == 2 && s.degrees[2].stage == 3
    end

    @testset "a point, and a reduced model with 1-simplices" begin
        P = input_model([Int32[1]], :contractible)
        r = homotopy_groups(P, 3; top = 0)
        @test [homotopy_group(r, k) for k in 2:3] == [Zh(0), Zh(0)]
        R3 = input_model([Int32[j for j in 1:5 if j != i] for i in 1:5], :reduce)
        r = homotopy_groups(R3, 4)
        @test [homotopy_group(r, k) for k in 2:4] == [Zh(0), Zh(1), Th(2)]
    end

    @testset "the budget" begin
        # peak_live: the driver always runs under a budget (the default one), so each degree that made a memory check has a reading
        r1 = homotopy_groups(sphere(3), 4; budget = ResourceBudget(seconds = 600.0))
        @test all(d.peak_live >= 0 for d in r1.degrees) && any(d.peak_live > 0 for d in r1.degrees)
        @test [homotopy_group(r1, k) for k in 2:4] == [Zh(0), Zh(1), Th(2)]
        r = homotopy_groups(sphere(3), 5; budget = ResourceBudget(seconds = 0.0))
        @test [d.status for d in r.degrees] == [:over_budget, :not_computed, :not_computed, :not_computed]
        @test r.degrees[1].limit === :time && r.degrees[1].group === nothing && homotopy_group(r, 2) === nothing
        r = homotopy_groups(sphere(3), 5; budget = ResourceBudget(bytes = 1))
        @test r.degrees[1].status === :over_budget && r.degrees[1].limit === :memory
        # a degree that is reached and finished within the budget stays computed; later ones may not
        r = homotopy_groups(sphere(3), 6; budget = ResourceBudget(seconds = 3.0))
        @test r.degrees[1].status === :computed && r.degrees[1].group == Zh(0)
        ok = [d.status for d in r.degrees]
        @test issorted([x === :computed ? 0 : 1 for x in ok])         # computed degrees first, then over_budget, then not_computed
    end

    @testset "the gate and the facets entry point" begin
        circle = [[1, 2], [2, 3], [1, 3]]
        r = homotopy_groups(circle, 3)
        @test r.pi1 == "nontrivial" && all(d.status === :not_computed && occursin("pi_1 gate", d.reason) for d in r.degrees)
        s3 = [[j for j in 1:5 if j != i] for i in 1:5]
        r = homotopy_groups(s3, 4; name = "S3", facets_sha256 = "00")
        @test r.pi1 == "trivial" && r.model === :contractible && r.counts == [1, 0, 0, 1] && r.facets_sha256 == "00" && r.name == "S3"
        @test [homotopy_group(r, k) for k in 2:4] == [Zh(0), Zh(1), Th(2)]
        r2 = homotopy_groups(s3, 4; model = :reduce)
        @test r2.counts == [1, 6, 10, 5] && [homotopy_group(r2, k) for k in 2:4] == [Zh(0), Zh(1), Th(2)]
    end

    @testset "the record fields" begin
        r = homotopy_groups(sphere(3), 4)
        d = JSON3.read(JSON3.write(homotopy_dict(r)))
        @test d[:schema] == "teocalli-homotopy-run/1" && d[:route] == "product" && d[:n] == 4
        e = d[:degrees][Symbol("4")]
        @test e[:status] == "computed" && e[:group][:free_rank] == 0 && collect(e[:group][:torsion]) == [2] && e[:stage] == 2
        @test haskey(e, :cost) && haskey(e[:cost], :cumulative_seconds) && haskey(e, :checks) && occursin("Whitehead tower", e[:method])
        @test Set(keys(d[:provenance])) == Set([:teocalli_commit, :julia, :date, :machine, :memory_measure])
        @test Set(keys(d[:provenance][:machine])) == Set([:cpu, :ram, :os]) && Set(keys(e[:cost][:machine])) == Set([:cpu, :ram, :os])
        z = JSON3.read(JSON3.write(homotopy_dict(homotopy_groups(sphere(3), 3; budget = ResourceBudget(seconds = 0.0)))))
        @test z[:degrees][Symbol("2")][:status] == "over_budget" && z[:degrees][Symbol("2")][:limit] == "time" && !haskey(z[:degrees][Symbol("2")], :group)
    end

    @testset "check_stages: the identities of every stage of a production run" begin
        using Teocalli: whitehead_base, stage_identity_failures, stage_checks, build_reduction, build_equivalence, morphism_add, WhiteheadStage
        plain = homotopy_groups(sphere(3), 5)
        for route in (:product, :summand)
            r = homotopy_groups(sphere(3), 5; route, check_stages = true)
            @test [homotopy_group(r, k) for k in 2:5] == [homotopy_group(plain, k) for k in 2:5]          # no value changes
            for d in r.degrees
                c = d.checks["stage_identities"]
                @test c["verdict"] == "pass" && c["seconds"] >= 0
                @test all(st -> isempty(st["failures"]) && st["degrees"][2] == d.k + 1, c["stages"])
            end
            # every stage of the tower is checked up to the degree after the last one it was used for
            covered = Dict{Int,Int}()
            for d in r.degrees, st in d.checks["stage_identities"]["stages"]
                covered[st["stage"]] = max(get(covered, st["stage"], -1), st["degrees"][2])
                @test st["degrees"][1] <= st["degrees"][2]
            end
            @test sort(collect(keys(covered))) == collect(1:r.last_stage.index)
            dd = JSON3.read(JSON3.write(homotopy_dict(r)))
            @test dd[:degrees][Symbol("4")][:checks][:stage_identities][:verdict] == "pass"
        end
        @test all(d -> isempty(d.checks), plain.degrees)                                               # off by default
        @test isempty(JSON3.read(JSON3.write(homotopy_dict(plain)))[:degrees][Symbol("3")][:checks])
        # a broken stage is caught: g of the right reduction doubled breaks f g = 1
        S1 = whitehead_base(sphere(3))
        E = S1.effective_equivalence; ρ = E.right_reduction
        bad = WhiteheadStage(S1.index, S1.set, S1.chains, build_equivalence(E.left_reduction, build_reduction(ρ.top_complex, ρ.bottom_complex, ρ.f, morphism_add(ρ.g, ρ.g), ρ.h)), S1.kill, S1.prev)
        fails = stage_identity_failures(bad, 4)
        @test !isempty(fails) && any(m -> occursin("fg", m), fails)
        @test !isempty(stage_identity_failures(bad, 4; from = 3)) && isempty(stage_identity_failures(bad, 4; from = 5))
        @test isempty(stage_identity_failures(S1, 4))
        c = stage_checks([bad], Dict{Int,Int}(), 4)
        @test c["verdict"] == "fail" && c["stages"][1]["degrees"] == [0, 4] && !isempty(c["stages"][1]["failures"])
        checked = Dict(S1.index => 4)
        @test isempty(stage_checks([bad], checked, 4)["stages"])                                      # already checked to degree 4: nothing to do
    end

    @testset "identities = :off | :sampled | :all" begin
        using Teocalli: whitehead_base, stage_identity_failures, stage_checks, build_reduction, build_equivalence, morphism_add, WhiteheadStage, identities_verdict
        import Random
        plain = homotopy_groups(sphere(3), 5; verbose = false)
        @test identities_verdict(plain).verdict === :not_run && identities_verdict(plain).mode === :off
        rs = homotopy_groups(sphere(3), 5; identities = :sampled, identity_sample = 3, identity_seed = 7, verbose = false)
        @test [homotopy_group(rs, k) for k in 2:5] == [homotopy_group(plain, k) for k in 2:5]
        for d in rs.degrees
            c = d.checks["stage_identities"]
            @test c["verdict"] == "pass" && c["mode"] == "sampled" && c["sample"] == 3 && c["seed"] == 7
        end
        v = identities_verdict(rs)
        @test v.verdict === :pass && v.mode === :sampled && v.degrees == [2, 3, 4, 5] && v.failures == 0
        @test occursin("Identity checks (sampled): passed", sprint(show, MIME"text/plain"(), rs))
        ra = homotopy_groups(sphere(3), 4; identities = :all, verbose = false)
        @test identities_verdict(ra).mode === :all && all(d -> d.checks["stage_identities"]["mode"] == "all", ra.degrees)
        rc = homotopy_groups(sphere(3), 4; check_stages = true, verbose = false)                 # the deprecated alias
        @test identities_verdict(rc).mode === :all && identities_verdict(rc).verdict === :pass
        @test_throws ArgumentError homotopy_groups(sphere(3), 3; identities = :some)
        @test_throws ArgumentError homotopy_groups(sphere(3), 3; identities = :sampled, check_stages = true)
        @test_throws ArgumentError homotopy_groups(sphere(3), 3; identities = :sampled, identity_sample = 0)
        # a broken stage is caught on a sample, and the same seed draws the same generators
        S1 = whitehead_base(cartesian_product(sphere(2), sphere(2)); top = 4); E = S1.effective_equivalence; ρ = E.right_reduction
        bad = WhiteheadStage(S1.index, S1.set, S1.chains, build_equivalence(E.left_reduction, build_reduction(ρ.top_complex, ρ.bottom_complex, ρ.f, morphism_add(ρ.g, ρ.g), ρ.h)), S1.kill, S1.prev)
        full = stage_identity_failures(bad, 3; limit = 10_000)
        f1 = stage_identity_failures(bad, 3; limit = 10_000, sample = 1, rng = Random.Xoshiro(11))
        f2 = stage_identity_failures(bad, 3; limit = 10_000, sample = 1, rng = Random.Xoshiro(11))
        @test !isempty(f1) && f1 == f2 && length(f1) < length(full)
        @test_throws ArgumentError stage_identity_failures(bad, 3; sample = 1)
        c = stage_checks([bad], Dict{Int,Int}(), 3; sample = 1, seed = 5)
        @test c["verdict"] == "fail" && c["mode"] == "sampled" && c["seed"] == 5
        c2 = stage_checks([bad], Dict{Int,Int}(), 3; sample = 1, seed = 5)
        @test c["stages"] == c2["stages"]
    end
end
