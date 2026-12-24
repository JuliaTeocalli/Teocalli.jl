# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: canonical results: to_dict, canonical_json, the readable shows, the statuses.
using Test
using Teocalli
using Teocalli: AbelianGroup, sphere, homotopy_groups, homotopy_group, homotopy_dict, to_dict, canonical_json, status_label, ExecutionConfig, ResourceBudget, request_cancel!,
    HomotopyDegree, homology, input_model, INJECT_OVERFLOW, not_reached, StageRecord, ModelInfo
import JSON

@testset "canonical results" begin
    @testset "canonical_json" begin
        a = Dict{String,Any}("b" => 1, "a" => [1, 2, Dict("z" => nothing, "y" => true)], "c" => "x\"y")
        b = Dict{String,Any}(); b["c"] = "x\"y"; b["a"] = [1, 2, Dict("y" => true, "z" => nothing)]; b["b"] = 1
        @test canonical_json(a) == canonical_json(b) == "{\"a\":[1,2,{\"y\":true,\"z\":null}],\"b\":1,\"c\":\"x\\\"y\"}"
        @test canonical_json(Dict(:q => :s, :p => 1.5)) == "{\"p\":1.5,\"q\":\"s\"}"
        @test canonical_json(Dict("x" => NaN)) == "{\"x\":null}" && canonical_json(Any[]) == "[]"
        @test JSON.parse(canonical_json(a)) == JSON.parse(JSON.json(a))
    end

    @testset "canonical_json: the escapes of strings are fixed bytes (they enter the hashes)" begin
        # These bytes equal what the previous serializer (JSON3.jl) wrote, which was checked on every Unicode scalar value; they are pinned so that a
        # change of the JSON library cannot change a canonical byte, and with it a hash, unnoticed.
        @test canonical_json("a\"b\\c/d") == "\"a\\\"b\\\\c/d\""
        @test canonical_json("tab\there\nnl\rcr\bbs\fff") == "\"tab\\there\\nnl\\rcr\\bbs\\fff\""
        @test canonical_json("\x01\x1f") == "\"\\u0001\\u001f\"" && canonical_json("\x7f") == "\"\\u007f\""
        @test canonical_json("é日本語😀\u2028") == "\"é日本語😀\u2028\""
    end

    @testset "a result: the same bytes with 1 and 4 workers and across runs" begin
        run1(w) = homotopy_groups(sphere(3), 5; exec = ExecutionConfig(workers = w), verbose = false, identities = :sampled, identity_seed = 3)
        r1 = run1(1); r4 = run1(4); r1b = run1(1)
        j1 = canonical_json(to_dict(r1))
        @test j1 == canonical_json(to_dict(r4)) == canonical_json(to_dict(r1b))
        @test !occursin("wall_seconds", j1) && !occursin("provenance", j1) && !occursin("peak_rss", j1) && !occursin("\"seconds\"", j1)
        d = to_dict(r1)
        @test d["schema"] == "teocalli-homotopy/1" && d["degrees"]["3"]["status"] == "computed" && d["degrees"]["3"]["group"]["free_rank"] == 1
        @test d["degrees"]["5"]["stage_record"]["cocycle_hash"] isa String && d["degrees"]["3"]["coefficients"] == "Int"
        # run = true adds the cost, the budget, the configuration and the provenance, under the old schema name; the rest is the same
        rd = to_dict(r1; run = true)
        @test rd["schema"] == "teocalli-homotopy-run/1" && haskey(rd, "provenance") && haskey(rd, "budget") && haskey(rd, "exec") && haskey(rd["degrees"]["3"], "cost")
        @test homotopy_dict(r1) == rd
        strip(x) = x isa AbstractDict ? Dict{String,Any}(k => strip(v) for (k, v) in x if !(k in ("cost", "provenance", "budget", "exec", "schema", "seconds"))) : x isa AbstractVector ? Any[strip(v) for v in x] : x
        @test canonical_json(strip(rd)) == canonical_json(strip(d))
    end

    @testset "to_dict of the parts" begin
        @test to_dict(AbelianGroup(1, [2, 4])) == Dict("free_rank" => 1, "torsion" => [2, 4])
        r = homotopy_groups(sphere(3), 4; verbose = false)
        H = r.degrees[3].homology
        dh = to_dict(H)
        @test dh["degree"] == 4 && dh["group"] == Dict("free_rank" => 0, "torsion" => [2]) && dh["moduli"] == [2] && dh["coefficients"] == "Int" && length(dh["cocycle_hash"]) == 64
        @test to_dict(r.degrees[3].record) == to_dict(r)["degrees"]["4"]["stage_record"]
        gate = Teocalli.Pi1.pi1_gate([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]])
        dg = to_dict(gate)
        @test dg["outcome"] == "trivial" && dg["components"][1]["kind"] == "tietze" && !haskey(dg["components"][1], "seconds") && haskey(to_dict(gate; run = true)["components"][1], "seconds")
        @test canonical_json(dg) == canonical_json(to_dict(Teocalli.Pi1.pi1_gate([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]])))
        X = input_model([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]], :contractible)
        dm = to_dict(X.info)
        @test dm["kind"] == "contractible" && dm["bases"] == 1 && dm["counts"] == [1, 0, 1]
        dc = to_dict(ExecutionConfig()); @test dc["source"] == "default" && haskey(dc, "memory_bytes")
    end

    @testset "statuses" begin
        st(r, k) = to_dict(r)["degrees"][string(k)]
        r = homotopy_groups(sphere(3), 4; budget = ResourceBudget(seconds = 0.0), verbose = false)
        @test st(r, 2)["status"] == "over_budget" && st(r, 2)["limit"] == "time" && status_label(r.degrees[1]) == "over_budget(time)" && st(r, 3)["status"] == "not_computed"
        r = homotopy_groups(sphere(3), 5; on_degree = d -> d.k == 3 && request_cancel!(), verbose = false)
        @test st(r, 3)["status"] == "computed" && st(r, 4)["status"] == "interrupted" && st(r, 5)["status"] == "interrupted" && status_label(r.degrees[3]) == "interrupted"
        r = Base.ScopedValues.with(() -> homotopy_groups(sphere(3), 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
        @test st(r, 2)["status"] == "overflow" && !isempty(st(r, 2)["reason"]) && st(r, 3)["status"] == "not_computed"
        lim = not_reached(4, :product, "BPL series bound"; status = :limitation)
        dl = to_dict(lim)
        @test dl["status"] == "limitation" && dl["limitation"] == "BPL series bound" && status_label(lim) == "limitation"
        r = homotopy_groups([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]], 2; verbose = false)
        @test haskey(to_dict(r), "degrees")
        # a memory stop
        r = homotopy_groups(sphere(3), 4; budget = ResourceBudget(bytes = 1_000_000), verbose = false)
        @test any(d -> d.status === :over_budget && d.limit === :memory, r.degrees) && any(d -> status_label(d) == "over_budget(memory)", r.degrees)
    end

    @testset "readable output" begin
        r = homotopy_groups(sphere(3), 5; verbose = false, identities = :sampled)
        txt = sprint(show, MIME"text/plain"(), r)
        @test occursin("pi_3 = Z", txt) && occursin("pi_4 = Z/2", txt) && occursin("Identity checks (sampled): passed", txt)
        dtxt = sprint(show, MIME"text/plain"(), r.degrees[3])
        @test occursin("pi_4 = Z/2", dtxt) && occursin("stage", dtxt) && occursin("identity checks (sampled): pass", dtxt)
        @test occursin("H_4 = Z/2", sprint(show, MIME"text/plain"(), r.degrees[3].homology)) && occursin("linear algebra in Int", sprint(show, MIME"text/plain"(), r.degrees[3].homology))
        @test occursin("X<4>", sprint(show, MIME"text/plain"(), r.degrees[3].record))
        gate = Teocalli.Pi1.pi1_gate([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]])
        gt = sprint(show, MIME"text/plain"(), gate)
        @test occursin("pi_1 gate: trivial", gt) && occursin("Tietze", gt)
        X = input_model([[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]], :contractible)
        @test occursin("Input model (contractible)", sprint(show, MIME"text/plain"(), X.info)) && occursin("ModelInfo(:contractible", sprint(show, X.info))
        part = homotopy_groups(sphere(3), 4; budget = ResourceBudget(seconds = 0.0), verbose = false)
        pt = sprint(show, MIME"text/plain"(), part)
        @test occursin("over budget (time)", pt) && occursin("Stopped at pi_2", pt) && occursin("ExecutionConfig", pt)
        @test sprint(show, MIME"text/plain"(), AbelianGroup(1, [2])) == "Z ⊕ Z/2" && string(AbelianGroup(1, [2])) == "Z + Z/2"
    end

    @testset "the common call: progress and a readable result" begin
        io = IOBuffer()
        old_delay = Teocalli.PROGRESS_DELAY[]
        Teocalli.PROGRESS_DELAY[] = 0.0          # the lines appear after 2 s of a run: a fast machine (a macOS runner) finishes this run sooner and would print none
        r = try; homotopy_groups(sphere(2), 6; progress_io = io); finally; Teocalli.PROGRESS_DELAY[] = old_delay; end        # no other keyword: the defaults of a personal user
        progress = String(take!(io))
        @test occursin("pi_", progress) && occursin("Teocalli:", progress)
        txt = sprint(show, MIME"text/plain"(), r)
        @test occursin("pi_2 = Z", txt) && occursin("pi_3 = Z", txt) && occursin("pi_6 = Z/12", txt)
        @test homotopy_group(r, 4) == AbelianGroup(0, [2]) && homotopy_group(r, 5) == AbelianGroup(0, [2])
        # silenced
        io = IOBuffer(); homotopy_groups(sphere(3), 4; progress_io = io, verbose = false); @test isempty(String(take!(io)))
    end
end
