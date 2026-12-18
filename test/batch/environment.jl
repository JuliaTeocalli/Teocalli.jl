# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the environment of a batch: the depot path and offline flag of a worker, the setup script, the start-up measurement and the sysimage advice. The shared read-only depot
# and the sysimage build are tested on Linux in CI (.github/workflows/cluster-sim.yml).
using Test
using Teocalli
using Teocalli: Batch, ExecutionConfig, GiB
using Teocalli.Batch: Job, ConstructorInput, MemoryClass, LocalBackend, SlurmBackend, MockScheduler, run_batch, job_id, read_record, worker_env, setup_script, slurm_script, sysimage_advice, measure_startup

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

@testset "batch environment" begin
    sep = Sys.iswindows() ? ";" : ":"
    @test worker_env() == Dict("JULIA_PKG_OFFLINE" => "true")
    @test worker_env(shared_depot = "/shared/depot", private_depot = "/tmp/priv") == Dict("JULIA_DEPOT_PATH" => "/tmp/priv" * sep * "/shared/depot" * sep, "JULIA_PKG_OFFLINE" => "true")
    @test worker_env(shared_depot = "/s", offline = false) == Dict("JULIA_DEPOT_PATH" => "/s" * sep)
    # the sysimage rule: start-up + compilation above 5 % of the median job
    @test sysimage_advice(startup = 3.0, compile = 12.0, median_job = 200.0) == (advise = true, fraction = 0.075)
    @test sysimage_advice(startup = 3.0, compile = 12.0, median_job = 600.0).advise === false && sysimage_advice(startup = 1, compile = 1, median_job = 0).advise
    # the setup script and the batch script with a shell variable in the depot path
    be = SlurmBackend(; scheduler = MockScheduler(), partition = "cpu", account = "acc", project = "/proj", julia = "/opt/julia/bin/julia",
                      env = worker_env(shared_depot = "/shared/depot", private_depot = "\$TMPDIR/teocalli-depot-\$SLURM_JOB_ID"))
    ss = setup_script(be, "/shared/depot"; cpus = 8, mem_gib = 32, time = "02:00:00")
    for line in ("#SBATCH --cpus-per-task=8", "#SBATCH --mem=32768M", "#SBATCH --time=02:00:00", "#SBATCH --partition=cpu", "#SBATCH --account=acc", "export JULIA_DEPOT_PATH=/shared/depot",
                 "/opt/julia/bin/julia --project=/proj", "Pkg.instantiate(); Pkg.precompile()")
        @test occursin(line, ss)
    end
    script = slurm_script(be, MemoryClass("c", ExecutionConfig(; memory = 4GiB, workers = 2)), "/m.json", 1, "/r", "t")
    @test occursin("export JULIA_DEPOT_PATH=\"\$TMPDIR/teocalli-depot-\$SLURM_JOB_ID$(sep)/shared/depot$(sep)\"", script) && occursin("export JULIA_PKG_OFFLINE=true", script) && occursin("/opt/julia/bin/julia", script)

    # a worker with a private depot in front of the shared one, offline
    mktempdir() do root; mktempdir() do priv
        shared = DEPOT_PATH[1]
        env = worker_env(; shared_depot = shared, private_depot = priv)
        be = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD, env)
        job = Job(ConstructorInput(:sphere, [2]), :_env; tag = "env")
        s = run_batch([job]; backend = be, classes = [MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))], root)
        info = read_record(root, job_id(job))["result"]
        @test s.outcomes[job_id(job)] == "complete" && info["offline"] == "true" && info["depots"][1] == priv && info["depots"][2] == shared
    end end

    # the start-up measurement (a fresh worker, two small jobs)
    m = measure_startup(; backend = LocalBackend(; preload = PRELOAD))
    @test m.startup > 0 && m.first_job > 0 && m.second_job > 0 && m.compile >= 0 && m.compile <= m.first_job
    @info "worker start $(round(m.startup; digits = 2)) s, first-job compilation about $(round(m.compile; digits = 2)) s (first job $(round(m.first_job; digits = 2)) s, second $(round(m.second_job; digits = 2)) s)"
end
