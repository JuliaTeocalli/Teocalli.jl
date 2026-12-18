# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: killing a worker during a job: the job keeps its streamed degrees, a rerun (or a retry in the same call) completes it, and no finished job is repeated.
using Test
using Teocalli
using Teocalli: Batch, ExecutionConfig, GiB
using Teocalli.Batch: Job, ConstructorInput, MemoryClass, LocalBackend, run_batch, job_id, read_record, read_partial

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")
probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)

# kill -9 the worker of `job` once it has streamed two parts (its pid is in the cost record of a part)
function kill_worker_of(root, job)
    id = job_id(job)
    @async begin
        lines = Batch.read_partial(root, id)
        while length(lines) < 2
            sleep(0.1); lines = Batch.read_partial(root, id)
        end
        @assert ccall(:uv_kill, Cint, (Cint, Cint), Int32(lines[1]["run"]["pid"]), 9) == 0       # libuv: SIGKILL on POSIX, TerminateProcess on Windows
    end
end

@testset "kill a worker, then rerun" begin
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    be = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD)
    done = probe(parts = 1, tag = "done"); victim = probe(parts = 6, nap = 0.7, tag = "victim"); retried = probe(parts = 5, nap = 0.7, tag = "retried")
    mktempdir() do root
        s0 = run_batch([done]; backend = be, classes = [cls], root)
        @test s0.outcomes[job_id(done)] == "complete"
        # a call with no retries: the killed job ends crashed, with the degrees it streamed
        k = kill_worker_of(root, victim)
        s1 = run_batch([done, victim]; backend = be, classes = [cls], root, crash_retries = 0)
        wait(k)
        r = read_record(root, job_id(victim))
        @test s1.outcomes[job_id(victim)] == "crashed" && r["outcome"] == "crashed" && length(r["attempts"]) == 1 && "1" in r["attempts"][1]["parts"] && "2" in r["attempts"][1]["parts"]
        @test occursin("worker", r["attempts"][1]["message"]) && length(read_record(root, job_id(done))["attempts"]) == 1                        # the finished job was not repeated
        # the rerun completes it; the degrees it recomputes agree with the ones that were streamed (no conflict)
        s2 = run_batch([done, victim]; backend = be, classes = [cls], root, crash_retries = 0)
        r = read_record(root, job_id(victim))
        @test s2.outcomes[job_id(victim)] == "complete" && [a["outcome"] for a in r["attempts"]] == ["crashed", "complete"] && isempty(r["conflicts"]) && sort(collect(keys(r["streamed"]))) == string.(1:6)
        @test length(read_record(root, job_id(done))["attempts"]) == 1 && s2.skipped == 1
        # with a retry allowed, one call does both
        k = kill_worker_of(root, retried)
        s3 = run_batch([retried]; backend = be, classes = [cls], root)
        wait(k)
        r = read_record(root, job_id(retried))
        @test s3.outcomes[job_id(retried)] == "complete" && [a["outcome"] for a in r["attempts"]] == ["crashed", "complete"] && isempty(r["conflicts"]) && length(s3.passes) == 2
    end
end
