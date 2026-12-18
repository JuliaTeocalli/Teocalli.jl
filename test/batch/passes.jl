# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch passes, prediction and resume rules: the rules as pure functions on records, the memory prediction on synthetic degrees, and a class ladder with real workers
# (a job killed in class 1 completes in class 2, a job that fits nowhere ends killed(memory) after pass 3), and a rerun that repeats nothing.
using Test
using Teocalli
using Teocalli: Batch, ExecutionConfig, GiB
using Teocalli.Batch: Job, ConstructorInput, MemoryClass, LocalBackend, run_batch, job_id, read_record, predict_peak, predicted_class, next_class, promote, degree_peaks

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")
probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)

@testset "batch passes" begin
    @testset "prediction" begin
        @test predict_peak([(2, 1.0e9), (3, 2.0e9), (4, 4.0e9), (5, 8.0e9)], 6) ≈ 1.6e10 rtol = 1e-9
        @test predict_peak([(1, 5.0e10), (2, 1.0e9), (3, 2.0e9), (4, 4.0e9)], 5) ≈ 8.0e9 rtol = 1e-9          # only the last three degrees count
        @test predict_peak([(2, 1.0e9), (2, 2.0e9)], 3) === nothing && predict_peak([(2, 1.0e9)], 3) === nothing && predict_peak(Tuple{Int,Float64}[], 3) === nothing
        @test predict_peak([(2, 1.0e9), (3, 1.0e9), (4, 1.0e9)], 9) ≈ 1.0e9 rtol = 1e-9
    end
    a = MemoryClass("a", ExecutionConfig(; memory = 2GiB)); b = MemoryClass("b", ExecutionConfig(; memory = 4GiB)); c = MemoryClass("c", ExecutionConfig(; memory = 16GiB))
    classes = [a, b, c]
    rec(out, cls, peaks = Pair{Int,Float64}[]) = Dict{String,Any}("outcome" => out, "attempts" => Any[Dict{String,Any}("class" => cls, "outcome" => out,
        "parts_run" => Dict{String,Any}(string(k) => Dict{String,Any}("cost" => Dict{String,Any}("peak_rss_bytes" => v * GiB)) for (k, v) in peaks))])
    @testset "the rules" begin
        @test promote(1, 3) == 2 && promote(2, 3) == 3 && promote(1, 1) == 1 && promote(2, 4) == 4 && promote(3, 4) == 4
        @test next_class(nothing, classes) == 1
        @test next_class(rec("complete", "a"), classes) === nothing
        for out in ("over_budget(memory)", "killed(memory)")
            @test next_class(rec(out, "a"), classes) == 2 && next_class(rec(out, "b"), classes) == 3 && next_class(rec(out, "c"), classes) === nothing
            @test next_class(rec(out, "a"), [a, b, c, MemoryClass("d", ExecutionConfig(; memory = 32GiB))]) == 2 && next_class(rec(out, "b"), [a, b, c, MemoryClass("d", ExecutionConfig(; memory = 32GiB))]) == 4
        end
        for out in ("over_budget(time)", "killed(time)", "limitation", "overflow", "not_computed", "error", "inconsistent")
            @test next_class(rec(out, "a"), classes) === nothing
        end
        @test next_class(rec("interrupted", "b"), classes) == 2
        @test next_class(rec("crashed", "a"), classes; crashes = 0) == 1 && next_class(rec("crashed", "a"), classes; crashes = 1, crash_retries = 1) == 1
        @test next_class(rec("crashed", "a"), classes; crashes = 2, crash_retries = 1) == 2 && next_class(rec("crashed", "c"), classes; crashes = 2) === nothing
        @test next_class(rec("crashed", "a"), classes; crashes = 1, crash_retries = 0) == 2
        @test next_class(rec("killed(memory)", "zzz"), classes) == 2                          # a class that is not in the list (the config changed): start from the first
        # prediction: growth that the next degree will not survive in class a or b goes straight to c
        g = rec("over_budget(memory)", "a", [2 => 0.4, 3 => 0.8, 4 => 1.6])
        @test degree_peaks(g) |> sort == [(2, 0.4 * GiB), (3, 0.8 * GiB), (4, 1.6 * GiB)]
        @test predicted_class(g, classes) == 3 && next_class(g, classes) == 3 && next_class(g, classes; predict = false) == 2
        @test next_class(rec("over_budget(memory)", "a", [2 => 0.5, 3 => 0.6, 4 => 0.7]), classes) == 2          # slow growth: the next class
        @test next_class(rec("interrupted", "a", [2 => 0.4, 3 => 0.8, 4 => 1.6]), classes) == 3               # a resumed job is sent where it will fit
        @test predicted_class(rec("x", "a", [2 => 0.4]), classes) == 1 && predicted_class(rec("x", "a", [2 => 5.0, 3 => 50.0]), classes) == 3
    end

    @testset "the class ladder with real workers" begin
        c1 = MemoryClass("c1", ExecutionConfig(; memory = 1GiB, workers = 1)); c2 = MemoryClass("c2", ExecutionConfig(; memory = 2GiB, workers = 1)); c3 = MemoryClass("c3", ExecutionConfig(; memory = 3GiB, workers = 1))
        fits = probe(parts = 2, tag = "fits"); needs = probe(parts = 1, mode = :need, mb = 1700); bloat = probe(parts = 1, mode = :bloat)
        be = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD)
        mktempdir() do root
            s = run_batch([fits, needs, bloat]; backend = be, classes = [c1, c2, c3], root, predict = false)
            @test s.outcomes[job_id(fits)] == "complete" && s.outcomes[job_id(needs)] == "complete" && s.outcomes[job_id(bloat)] == "killed(memory)" && !s.stopped
            classes_of(j) = [a["class"] for a in read_record(root, job_id(j))["attempts"]]
            @test classes_of(fits) == ["c1"] && classes_of(needs) == ["c1", "c2"] && classes_of(bloat) == ["c1", "c2", "c3"]
            @test [a["outcome"] for a in read_record(root, job_id(needs))["attempts"]] == ["killed(memory)", "complete"]
            @test length(s.passes) == 3 && s.passes[1].counts == Dict("complete" => 1, "killed(memory)" => 2) && s.passes[2].counts == Dict("complete" => 1, "killed(memory)" => 1) && s.passes[3].counts == Dict("killed(memory)" => 1)
            @test s.passes[1].classes == ["c1"] && s.passes[2].classes == ["c2"] && s.passes[3].classes == ["c3"] && s.skipped == 0
            txt = sprint(show, MIME"text/plain"(), s)
            @test occursin("pass 3", txt) && occursin("killed(memory): 1", txt) && Teocalli.to_dict(s)["passes"][2]["jobs"] == 2
            # a rerun repeats nothing: the finished jobs are skipped, the job that failed in the largest class is not tried again
            s2 = run_batch([fits, needs, bloat]; backend = be, classes = [c1, c2, c3], root, predict = false)
            @test isempty(s2.passes) && s2.skipped == 2 && s2.outcomes == s.outcomes
            @test classes_of(needs) == ["c1", "c2"] && classes_of(bloat) == ["c1", "c2", "c3"]
        end
    end
end
