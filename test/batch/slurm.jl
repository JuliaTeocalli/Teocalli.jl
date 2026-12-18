# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Teocalli.Batch slurm backend against the mock scheduler: the real batch script, its trap and the share runner, the script and the config file, and the same bytes as a direct call.
using Test
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, sphere, moore_space, ExecutionConfig, GiB, MiB
using Teocalli.Batch: Job, ConstructorInput, job_id, constructor_job, read_record, LocalBackend, SlurmBackend, MockScheduler, MemoryClass, run_batch, partial_path, slurm_script, signal!, slurm_time_seconds

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

probe(; kw...) = Job(ConstructorInput(:sphere, [2]), :_probe; kw...)

@testset "batch slurm backend" begin
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    jobs = [constructor_job(:sphere, 3; n = 4), constructor_job(:moore_space, 3, 2; n = 4), constructor_job(:sphere, 2; n = 3)]
    direct = Dict(job_id(jobs[1]) => canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false))),
                  job_id(jobs[2]) => canonical_json(to_dict(homotopy_groups(moore_space(3, 2), 4; verbose = false))),
                  job_id(jobs[3]) => canonical_json(to_dict(homotopy_groups(sphere(2), 3; verbose = false))))
    results(root, s) = Dict(id => canonical_json(read_record(root, id)["result"]) for id in s.ids)

    @testset "slurm against the mock scheduler" begin
        # the batch script and the config file
        be = SlurmBackend(; scheduler = MockScheduler(), partition = "cpu", account = "acc", extra_sbatch = ["--constraint=skylake"], signal_margin = 120, project = "/proj", env = Dict("A" => "b c"))
        script = slurm_script(be, MemoryClass("big", ExecutionConfig(; memory = 17 * GiB, workers = 8); time = "1-02:00:00"), "/m/x.json", 5, "/r", "tag1")
        for line in ("#SBATCH --array=0-4", "#SBATCH --cpus-per-task=8", "#SBATCH --mem=$(cld(round(Int, 17 * GiB / 0.85), MiB))M", "#SBATCH --time=1-02:00:00", "#SBATCH --signal=B:USR1@120",
                     "#SBATCH --partition=cpu", "#SBATCH --account=acc", "#SBATCH --constraint=skylake", "trap 'touch \"\$TEOCALLI_CANCEL_FILE\"' USR1", "export A='b c'")
            @test occursin(line, script)
        end
        @test slurm_time_seconds("1-02:00:00") == 93600 && slurm_time_seconds("90") == 5400 && slurm_time_seconds("10:30") == 630 && slurm_time_seconds("04:00:00") == 14400
        mktempdir() do dir
            cfg = joinpath(dir, "slurm.json")
            write(cfg, """{"partition":"p","account":"a","max_tasks":7,"jobs_per_task":3,"signal_margin":200,"poll_seconds":1,"env":{"X":"1"},
                           "classes":[{"name":"small","cpus":2,"mem_gib":8,"time":"02:00:00","seconds":600},{"name":"large","cpus":8,"mem_gib":64}]}""")
            b = SlurmBackend(cfg)
            @test b.partition == "p" && b.max_tasks == 7 && b.signal_margin == 200 && b.env == Dict("X" => "1") && [c.name for c in b.classes] == ["small", "large"]
            @test b.classes[1].exec.memory == round(Int, 0.85 * 8 * GiB) && b.classes[1].exec.workers == 2 && b.classes[1].exec.seconds == 600 && b.classes[2].exec.seconds == Inf && b.classes[1].time == "02:00:00"
            write(cfg, """{"partitions":"p","classes":[{"name":"s","mem_gib":1}]}""")
            @test_throws ArgumentError SlurmBackend(cfg)
            write(cfg, """{"partition":"p"}"""); @test_throws ArgumentError SlurmBackend(cfg)
        end

        # the same jobs as an array of two tasks: the same bytes as the local pool and as a direct call
        mktempdir() do root
            mock = MockScheduler()
            be = SlurmBackend(; scheduler = mock, poll_seconds = 0.5, jobs_per_task = 2, restart_rss = 0.9, preload = PRELOAD, classes = [MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))])
            s = run_batch(jobs; backend = be, root = root)
            @test all(==("complete"), values(s.outcomes)) && !s.stopped
            @test results(root, s) == direct
            @test length(only(values(mock.procs))) == 2                                                          # 3 jobs, 2 per task: two tasks
            @test length(unique(read_record(root, id)["attempts"][1]["worker_pid"] for id in s.ids)) == 2
        end

        # the warning signal: the running job stops as interrupted with its finished parts, the share stops, the batch is stopped
        mktempdir() do root
            mock = MockScheduler()
            be = SlurmBackend(; scheduler = mock, poll_seconds = 0.5, restart_rss = 0.9, preload = PRELOAD, signal_margin = 60, classes = [MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))])
            h = probe(parts = 2, mode = :hang, nap = 0.1); after = probe(parts = 1, tag = "after")
            sender = @async begin
                while isempty(mock.procs) || !isfile(partial_path(root, job_id(h))); sleep(0.1); end
                sleep(0.5); signal!(mock, first(keys(mock.procs)), 0)
            end
            s = run_batch([h, after]; backend = be, root = root)
            wait(sender)
            r = read_record(root, job_id(h))
            @test s.stopped && r["outcome"] == "interrupted" && sort(collect(keys(r["streamed"]))) == ["1", "2"]
            @test s.outcomes[job_id(after)] == "not_run" || s.outcomes[job_id(after)] == "complete"              # the share stopped; the other job is either done before the hang or left for a rerun
        end
    end
end
