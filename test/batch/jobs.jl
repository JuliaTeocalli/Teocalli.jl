# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch jobs and result files: ids, refusals, the atomic write, the stream and its merge into a record, orphans, one job run in this process.
using Test
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, sphere
using Teocalli.Batch: Job, ConstructorInput, FacetInput, job_id, job_dict, job_from_dict, constructor_job, facet_job, environment_identity, read_record, write_atomic, PartWriter, write_part!,
    finish_attempt!, absorb_orphan!, record_path, partial_path, next_attempt, execute_job!
import JSON3

@testset "batch jobs and results" begin
    mktempdir() do root
        # ids: stable, content-addressed, independent of keyword order and of resources
        j1 = constructor_job(:sphere, 3; n = 5)
        @test job_id(j1) == job_id(constructor_job(:sphere, 3; n = 5)) && length(job_id(j1)) == 64
        @test job_id(j1) == job_id(Job(ConstructorInput(:sphere, [3]), :homotopy_groups; n = 5))
        @test job_id(constructor_job(:sphere, 3; n = 5, route = :product, identities = :off)) == job_id(constructor_job(:sphere, 3; identities = :off, route = "product", n = 5))
        @test job_id(j1) != job_id(constructor_job(:sphere, 3; n = 6)) && job_id(j1) != job_id(constructor_job(:sphere, 4; n = 5)) && job_id(j1) != job_id(constructor_job(:sphere, 3; n = 5, route = :summand))
        env = environment_identity()
        @test job_id(j1; environment = env) == job_id(j1)
        @test job_id(j1; environment = merge(env, Dict("manifest" => "other"))) != job_id(j1)
        @test job_id(j1; environment = merge(env, Dict("julia" => "0.0.0"))) != job_id(j1) && job_id(j1; environment = merge(env, Dict("teocalli" => "9.9.9"))) != job_id(j1)
        # job_dict round trip (through JSON, as a worker receives it)
        for j in (j1, constructor_job(:moore_space, 5, 2; n = 4, identities = :sampled), constructor_job(:sphere_wedge, 2, 3, 3; n = 3))
            d = JSON3.read(canonical_json(job_dict(j)))
            @test job_id(job_from_dict(Batch.plain(d))) == job_id(j)
        end
        # facet files: the id follows the content and the stem, not the place
        f1 = joinpath(root, "a"); mkpath(f1); f2 = joinpath(root, "b"); mkpath(f2)
        write(joinpath(f1, "S2.txt"), "1,2,3\n1,2,4\n1,3,4\n2,3,4\n"); cp(joinpath(f1, "S2.txt"), joinpath(f2, "S2.txt"))
        @test job_id(facet_job(joinpath(f1, "S2.txt"); n = 3)) == job_id(facet_job(joinpath(f2, "S2.txt"); n = 3))
        @test job_id(facet_job(joinpath(f1, "S2.txt"); n = 3)) != job_id(facet_job(joinpath(f1, "S2.txt"); n = 3, name = "other"))
        write(joinpath(f2, "S2.txt"), "1,2,3\n1,2,4\n1,3,4\n")
        @test job_id(facet_job(joinpath(f1, "S2.txt"); n = 3)) != job_id(facet_job(joinpath(f2, "S2.txt"); n = 3))
        jf = facet_job(joinpath(f1, "S2.txt"); n = 3)
        write(joinpath(f1, "S2.txt"), "1,2,3\n")                                   # the file changes after the job was made
        @test_throws ErrorException Batch.load_input(jf.input)
        # refusals
        @test_throws ArgumentError constructor_job(:sphere, 3; n = 5, budget = 1)                 # not a keyword of the invariant
        @test_throws ArgumentError constructor_job(:sphere, 3)                                     # n is required
        @test_throws ArgumentError constructor_job(:klein_bottle, 1; n = 3)                        # not a registered constructor
        @test_throws ArgumentError constructor_job(:sphere, 3; n = 5, model = :minimal)              # a model is for facets
        @test_throws ArgumentError Job(ConstructorInput(:sphere, [3]), :not_an_invariant; n = 2)
        @test_throws ArgumentError constructor_job(:sphere, 3; n = [1, 2])
        @test_throws ArgumentError facet_job(joinpath(root, "missing.txt"); n = 3)

        # the atomic write leaves no temporary file
        p = joinpath(root, "x", "y.json")
        write_atomic(p, "{\"a\":1}"); write_atomic(p, "{\"a\":2}")
        @test read(p, String) == "{\"a\":2}" && readdir(dirname(p)) == ["y.json"]

        # the stream and its merge into a record
        job = constructor_job(:sphere, 3; n = 4); id = job_id(job)
        @test read_record(root, id) === nothing && next_attempt(root, id) == 1
        w = PartWriter(root, id, 1)
        write_part!(w, "2", Dict("status" => "computed", "group" => Dict("free_rank" => 0, "torsion" => Int[])), Dict("cost" => Dict("peak_rss_bytes" => 10)))
        write_part!(w, "3", Dict("status" => "computed", "group" => Dict("free_rank" => 1, "torsion" => Int[])), Dict("cost" => Dict("peak_rss_bytes" => 20)))
        close(w)
        open(partial_path(root, id), "a") do io; write(io, "{\"attempt\":1,\"key\":\"4\",\"canon"); end         # a torn last line
        @test length(Batch.read_partial(root, id)) == 2
        att = Dict{String,Any}("attempt" => 1, "class" => "small", "outcome" => "killed(memory)", "seconds" => 1.5, "peak_rss_bytes" => 99, "exec" => nothing, "provenance" => nothing)
        rec = finish_attempt!(root, job, id, att)
        @test rec["outcome"] == "killed(memory)" && rec["result"] === nothing && sort(collect(keys(rec["streamed"]))) == ["2", "3"] && rec["attempts"][1]["parts"] == ["2", "3"]
        @test !isfile(partial_path(root, id)) && isfile(record_path(root, id)) && basename(dirname(record_path(root, id))) == id[1:2]
        @test read_record(root, id)["attempts"][1]["parts_run"]["3"]["cost"]["peak_rss_bytes"] == 20
        @test finish_attempt!(root, job, id, att)["attempts"] |> length == 1                         # closing twice changes nothing
        @test next_attempt(root, id) == 2
        # a second attempt that recomputes degree 3 the same, and degree 4 new; then one that disagrees
        w = PartWriter(root, id, 2)
        write_part!(w, "3", Dict("status" => "computed", "group" => Dict("free_rank" => 1, "torsion" => Int[])), Dict("cost" => Dict("peak_rss_bytes" => 25)))
        write_part!(w, "4", Dict("status" => "computed", "group" => Dict("free_rank" => 0, "torsion" => [2])), Dict("cost" => Dict("peak_rss_bytes" => 30)))
        close(w)
        rec = finish_attempt!(root, job, id, Dict{String,Any}("attempt" => 2, "class" => "big", "outcome" => "complete", "seconds" => 2.0, "peak_rss_bytes" => 100), result = Dict("n" => 4))
        @test rec["outcome"] == "complete" && rec["result"] == Dict("n" => 4) && sort(collect(keys(rec["streamed"]))) == ["2", "3", "4"] && isempty(rec["conflicts"])
        w = PartWriter(root, id, 3); write_part!(w, "3", Dict("status" => "computed", "group" => Dict("free_rank" => 2, "torsion" => Int[])), Dict()); close(w)
        rec = finish_attempt!(root, job, id, Dict{String,Any}("attempt" => 3, "class" => "big", "outcome" => "complete", "seconds" => 2.0, "peak_rss_bytes" => 100))
        @test rec["outcome"] == "inconsistent" && length(rec["conflicts"]) == 1 && rec["conflicts"][1]["key"] == "3" && rec["streamed"]["3"]["group"]["free_rank"] == 1

        # an orphan stream (the controller and the worker were killed): closed as a crashed attempt, its degrees kept
        job2 = constructor_job(:sphere, 4; n = 3); id2 = job_id(job2)
        w = PartWriter(root, id2, 1); write_part!(w, "2", Dict("status" => "computed"), Dict("cost" => Dict())); close(w)
        @test absorb_orphan!(root, job2, id2)
        r2 = read_record(root, id2)
        @test r2["outcome"] == "crashed" && r2["streamed"]["2"]["status"] == "computed" && length(r2["attempts"]) == 1 && !isfile(partial_path(root, id2))
        @test !absorb_orphan!(root, job2, id2)
        # a stream of an attempt that was closed already is only removed
        w = PartWriter(root, id2, 1); write_part!(w, "2", Dict("status" => "computed"), Dict()); close(w)
        @test !absorb_orphan!(root, job2, id2) && !isfile(partial_path(root, id2)) && length(read_record(root, id2)["attempts"]) == 1

        # one job run in this process: the record holds the canonical result of a direct call
        job3 = constructor_job(:sphere, 3; n = 3); id3 = job_id(job3)
        out = execute_job!(root, job3, id3, 1, "here", Teocalli.ExecutionConfig())
        @test out.outcome == "complete"
        r3 = read_record(root, id3)
        direct = homotopy_groups(sphere(3), 3; verbose = false)
        @test canonical_json(r3["result"]) == canonical_json(to_dict(direct)) && r3["outcome"] == "complete"
        @test r3["streamed"]["3"]["group"] == Dict("free_rank" => 1, "torsion" => [])
        @test r3["attempts"][1]["parts"] == ["2", "3"] && r3["attempts"][1]["parts_run"]["3"]["cost"]["peak_rss_bytes"] > 0 && r3["attempts"][1]["exec"]["source"] == "default"
        # an invariant that fails is an `error` outcome with the message, not an exception
        job4 = constructor_job(:sphere, 3; n = 3); Batch.register_constructor!(:_boom, () -> error("no such space"))
        bad = Job(ConstructorInput(:_boom, Int[]), :homotopy_groups; n = 3); id4 = job_id(bad)
        @test execute_job!(root, bad, id4, 1, "here", Teocalli.ExecutionConfig()).outcome == "error"
        @test occursin("no such space", read_record(root, id4)["attempts"][1]["message"])
    end
end
