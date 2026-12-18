# SPDX-License-Identifier: GPL-3.0-or-later
# Cluster simulation, job 2: a real single-node Slurm (sbatch, squeue, scancel) with the SlurmScheduler of Teocalli.Batch. Checks:
#   - a job array with --mem, --cpus-per-task, --time and --signal gives the same bytes as a local run;
#   - the warning signal (`scancel --signal=USR1 --batch`) makes a running job stop as `interrupted` with its finished parts kept, and the batch `stopped`;
#   - `scancel` of the array while jobs run, then a rerun on the same root completes every job without repeating a finished one.
# Method: the scheduler's command-line interface; ref: sbatch(1), scancel(1) (--signal, --batch), squeue(1).
using Test, Teocalli
using Teocalli: ExecutionConfig, GiB, MiB, canonical_json, to_dict, homotopy_groups, sphere, moore_space
using Teocalli.Batch
using Teocalli.Batch: partial_path

const PRELOAD = abspath(joinpath(@__DIR__, "..", "batch", "preload_probe.jl"))
include(PRELOAD)
probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)
results(root, s) = Dict(id => canonical_json(read_record(root, id)["result"]) for id in s.ids)
slurm_ids() = String[strip(l) for l in eachline(`squeue -h -r -o %i`) if !isempty(strip(l))]
wait_for(f; timeout = 120) = (t0 = time(); while !f() && time() - t0 < timeout; sleep(0.5); end; f())

@testset "real Slurm" begin
    @test success(`sinfo -h`)
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1); time = "00:05:00")
    be(; kw...) = SlurmBackend(; poll_seconds = 1, signal_margin = 60, restart_rss = 0.9, preload = PRELOAD, project = abspath(joinpath(@__DIR__, "..")), classes = [cls], kw...)

    @testset "same bytes as a direct call" begin
        jobs = [constructor_job(:sphere, 3; n = 4), constructor_job(:moore_space, 3, 2; n = 4), constructor_job(:sphere, 2; n = 3)]
        direct = Dict(job_id(jobs[1]) => canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false))),
                      job_id(jobs[2]) => canonical_json(to_dict(homotopy_groups(moore_space(3, 2), 4; verbose = false))),
                      job_id(jobs[3]) => canonical_json(to_dict(homotopy_groups(sphere(2), 3; verbose = false))))
        mktempdir(abspath(".")) do root
            s = run_batch(jobs; backend = be(jobs_per_task = 2), root)
            @test all(==("complete"), values(s.outcomes)) && !s.stopped
            @test results(root, s) == direct
        end
    end

    @testset "the warning signal gives interrupted with the finished parts" begin
        mktempdir(abspath(".")) do root
            h = probe(parts = 2, mode = :hang, nap = 0.1)
            task = @async run_batch([h]; backend = be(), root)
            @test wait_for(() -> isfile(partial_path(root, job_id(h))))
            for id in slurm_ids(); run(`scancel --signal=USR1 --batch $id`); end
            s = fetch(task)
            r = read_record(root, job_id(h))
            @test r["outcome"] == "interrupted"
            @test length(r["streamed"]) == 2                                              # both parts were kept
            @test s.stopped
        end
    end

    @testset "scancel, then a rerun resumes" begin
        mktempdir(abspath(".")) do root
            h = probe(parts = 2, mode = :hang, nap = 0.1); after = probe(parts = 1, tag = "after"); done = probe(parts = 1, tag = "done")
            first_run = @async run_batch([done, h, after]; backend = be(), root)
            @test wait_for(() -> isfile(partial_path(root, job_id(h))))
            for id in slurm_ids(); run(`scancel $id`); end
            fetch(first_run)
            # the rerun, with a probe that does not hang: new job with the same input but another mode is another job, so the hung one is replaced by an equal job that completes
            h2 = probe(parts = 2, tag = "h2")
            s = run_batch([done, h2, after]; backend = be(), root)
            @test all(==("complete"), values(s.outcomes))
            @test length(read_record(root, job_id(done))["attempts"]) == 1                 # a job finished before the cancel is not repeated
        end
    end
end
