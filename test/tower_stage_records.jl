# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the record of each tower stage in a result: H_j(X<k>) = 0 for 0 < j < k and H_k(X<k>) = pi_k, what was killed, the hash of the cocycles, the full homology.
using Test
using Teocalli
using Teocalli: homotopy_groups, homotopy_group, homotopy_dict, sphere, StageRecord, cocycle_hash, moduli_group, AbelianGroup, ExecutionConfig, with_fields, iszero_group, ResourceBudget
import JSON3

@testset "stage records" begin
    r = homotopy_groups(sphere(3), 6; verbose = false)
    @test all(d -> d.status === :computed, r.degrees)
    for d in r.degrees
        R = d.record
        @test R isa StageRecord && R.k == d.k && R.stage == d.stage && R.route === :product && length(R.homology) == d.k
        @test all(iszero_group, R.homology[1:d.k - 1]) && R.homology[d.k] == d.group          # Hurewicz: H_j = 0 for 0 < j < k, H_k = pi_k
        @test R.homology == d.stage_homology
    end
    # what was killed: nothing for pi_2 and pi_3 of S^3 (pi_2 = 0), pi_3 = Z at the start of degree 4, pi_4 = Z/2 at the start of degree 5
    recs = Dict(d.k => d.record for d in r.degrees)
    @test isempty(recs[2].killed) && recs[2].cocycle_hash === nothing && isempty(recs[3].killed)
    @test length(recs[4].killed) == 1 && recs[4].killed[1].n == 3 && recs[4].killed[1].moduli == [0] && recs[4].killed[1].group == AbelianGroup(1, Int[])
    @test length(recs[5].killed) == 1 && recs[5].killed[1].n == 4 && recs[5].killed[1].moduli == [2] && recs[5].killed[1].group == AbelianGroup(0, [2])
    @test recs[4].cocycle_hash isa String && length(recs[4].cocycle_hash) == 64 && recs[4].cocycle_hash != recs[5].cocycle_hash
    @test recs[4].killed[1].stage == recs[4].stage

    # the hash is a function of the class: the same on a second run, with one worker, and for the other route; it differs between spaces
    r2 = homotopy_groups(sphere(3), 6; verbose = false, exec = with_fields(ExecutionConfig(); workers = 1))
    @test [d.record.cocycle_hash for d in r2.degrees] == [d.record.cocycle_hash for d in r.degrees]
    rs = homotopy_groups(sphere(3), 6; verbose = false, route = :summand)
    @test [d.record.cocycle_hash for d in rs.degrees] == [d.record.cocycle_hash for d in r.degrees]
    @test all(d.record.route === :summand for d in rs.degrees) && all(d.record.homology[d.k] == d.group for d in rs.degrees)
    rc = homotopy_groups(sphere(2), 5; verbose = false)
    @test rc.degrees[2].record.cocycle_hash !== nothing && rc.degrees[2].record.killed[1].n == 2 && rc.degrees[2].record.cocycle_hash != recs[4].cocycle_hash

    # the several summands of one kill (pi_4 of a wedge has two): one stage per summand on the summand route, one on the product route
    for route in (:product, :summand)
        rw = homotopy_groups(Teocalli.sphere_wedge(2, 2), 3; verbose = false, route)
        k3 = rw.degrees[2].record
        @test sum(length(x.moduli) for x in k3.killed) == 2 && all(x.n == 2 for x in k3.killed)
        @test length(k3.killed) == (route === :product ? 1 : 2)
    end

    # the full homology of the stage: up to N + 1, the same groups as before in the degrees up to k
    rf = homotopy_groups(sphere(3), 4; verbose = false, tower_homology = :full)
    @test all(d -> length(d.record.homology) == 5, rf.degrees)
    @test all(d -> d.record.homology[1:d.k] == d.stage_homology, rf.degrees) && [homotopy_group(rf, k) for k in 2:4] == [homotopy_group(r, k) for k in 2:4]
    @test_throws ArgumentError homotopy_groups(sphere(3), 3; tower_homology = :everything)

    # the canonical dictionary carries the record, and the same input gives the same bytes
    dd = homotopy_dict(r)["degrees"]
    @test dd["4"]["stage_record"]["killed"][1]["moduli"] == [0] && dd["4"]["stage_record"]["cocycle_hash"] == recs[4].cocycle_hash && length(dd["4"]["stage_record"]["homology"]) == 4
    js(x) = JSON3.write(Dict(k => v["stage_record"] for (k, v) in x))
    @test js(homotopy_dict(r2)["degrees"]) == js(dd)

    # a degree that was not computed has no record
    rb = homotopy_groups(sphere(3), 4; verbose = false, budget = ResourceBudget(seconds = 0.0))
    @test all(d -> d.record === nothing, rb.degrees)

    # the helpers
    @test moduli_group([0, 2, 0, 4]) == AbelianGroup(2, [2, 4]) && moduli_group(Int[]) == AbelianGroup(0, Int[])
end
