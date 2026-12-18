# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: killing the controller: the worker sees the end of its pipe and stops its job as `interrupted` with the degrees it finished; a rerun completes the batch, repeating
# nothing that was finished.
using Test
using Teocalli
using Teocalli: Batch, ExecutionConfig, GiB
using Teocalli.Batch: Job, ConstructorInput, MemoryClass, LocalBackend, run_batch, job_id, read_record, partial_path, record_path

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")
probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)

@testset "kill the controller, then rerun" begin
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    be = LocalBackend(; workers = 2, restart_rss = 0.9, preload = PRELOAD)
    quick = probe(parts = 1, tag = "quick"); slow = probe(parts = 8, nap = 0.8, tag = "slow")
    mktempdir() do root
        script = joinpath(root, "controller.jl")
        write(script, """
            using Teocalli
            using Teocalli.Batch
            include($(repr(PRELOAD)))
            probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)
            cls = MemoryClass("med", Teocalli.ExecutionConfig(; memory = 3 * 2^30, workers = 1))
            run_batch([probe(parts = 1, tag = "quick"), probe(parts = 8, nap = 0.8, tag = "slow")]; backend = LocalBackend(; workers = 2, restart_rss = 0.9, preload = $(repr(PRELOAD))), classes = [cls], root = $(repr(joinpath(root, "batch"))))
            """)
        batch = joinpath(root, "batch")
        proc = run(`$(Base.julia_cmd()) --project=$(Base.active_project()) --startup-file=no $script`; wait = false)
        t0 = time()
        while time() - t0 < 120 && !(isfile(record_path(batch, job_id(quick))) && length(Batch.read_partial(batch, job_id(slow))) >= 2)
            sleep(0.2)
        end
        @test isfile(record_path(batch, job_id(quick))) && length(Batch.read_partial(batch, job_id(slow))) >= 2
        kill(proc, Base.SIGKILL); wait(proc)
        # the worker sees the end of its pipe: it stops the job as `interrupted` and closes the attempt itself
        t0 = time()
        while time() - t0 < 60 && !isfile(record_path(batch, job_id(slow))); sleep(0.2); end
        r = read_record(batch, job_id(slow))
        @test r !== nothing
        r === nothing || @test r["attempts"][1]["outcome"] in ("interrupted", "crashed")
        r === nothing || @test length(r["attempts"][1]["parts"]) >= 2
        @test !isfile(partial_path(batch, job_id(slow)))
        quick_attempts = length(read_record(batch, job_id(quick))["attempts"])
        s = run_batch([quick, slow]; backend = be, classes = [cls], root = batch)
        r = read_record(batch, job_id(slow))
        @test s.outcomes[job_id(slow)] == "complete" && s.outcomes[job_id(quick)] == "complete" && s.skipped == 1
        @test length(read_record(batch, job_id(quick))["attempts"]) == quick_attempts == 1                                       # not repeated
        @test [a["outcome"] for a in r["attempts"]][end] == "complete" && length(r["attempts"]) == 2 && isempty(r["conflicts"]) && sort(collect(keys(r["streamed"]))) == string.(1:8)
    end
end
