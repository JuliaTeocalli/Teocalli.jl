# SPDX-License-Identifier: GPL-3.0-or-later
# Cluster simulation, job 3: the environment of a cluster node. A depot is set up once (setup_depot), then workers run with a private depot in front of the shared one, which is made
# read-only, and with JULIA_PKG_OFFLINE=true; a compute job must still run. Then (when TEOCALLI_SYSIMAGE names a file built by contrib/sysimage.jl) a worker started with `--sysimage` runs a job.
# Method: depots as cluster sites lay them out; ref: Julia manual, "Environment variables" (JULIA_DEPOT_PATH, JULIA_PKG_OFFLINE).
using Test, Teocalli
using Teocalli: ExecutionConfig, GiB, canonical_json, to_dict, homotopy_groups, sphere
using Teocalli.Batch

@testset "depots and sysimage" begin
    proj = abspath(joinpath(@__DIR__, ".."))
    mktempdir() do dir
        shared = joinpath(dir, "shared"); private = joinpath(dir, "private")
        setup_depot(shared; project = proj)
        @test isdir(joinpath(shared, "compiled"))
        run(`chmod -R a-w $shared`)
        try
            cls = MemoryClass("med", ExecutionConfig(; memory = 2GiB, workers = 1))
            env = worker_env(; shared_depot = shared, private_depot = private, offline = true)
            job = constructor_job(:sphere, 3; n = 4)
            root = joinpath(dir, "root")
            s = run_batch([job]; backend = LocalBackend(; project = proj, env), classes = [cls], root)
            @test all(==("complete"), values(s.outcomes))
            @test canonical_json(read_record(root, job_id(job))["result"]) == canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false)))
        finally
            run(`chmod -R u+w $shared`)
        end
    end
    img = get(ENV, "TEOCALLI_SYSIMAGE", "")
    if !isempty(img)
        @test isfile(img)
        mktempdir() do root
            job = constructor_job(:sphere, 3; n = 4)
            cls = MemoryClass("med", ExecutionConfig(; memory = 2GiB, workers = 1))
            s = run_batch([job]; backend = LocalBackend(; project = proj, julia_flags = ["--sysimage=$img"]), classes = [cls], root)
            @test all(==("complete"), values(s.outcomes))
            @test canonical_json(read_record(root, job_id(job))["result"]) == canonical_json(to_dict(homotopy_groups(sphere(3), 4; verbose = false)))
        end
    end
end
