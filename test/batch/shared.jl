# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: shared data for a batch: a read-only store for compute jobs, the pass that builds it, large items staged to node-local scratch at worker start, concurrent writers that
# never leave a torn file. The blobs are synthetic.
using Test
using Teocalli
using Teocalli: Batch, ExecutionConfig, GiB, store_put!, store_get, store_path, cache_dir
using Teocalli.Batch: Job, ConstructorInput, MemoryClass, LocalBackend, run_batch, build_store_pass, stage_store, with_store, job_id, read_record

include(joinpath(@__DIR__, "preload_probe.jl"))
const PRELOAD = joinpath(@__DIR__, "preload_probe.jl")

@testset "shared data" begin
    @testset "staging" begin
        mktempdir() do shared; mktempdir() do dst
            write(joinpath(shared, Teocalli.STORE_MARKER), "marker\n")
            store_put!("big", fill(0x07, 5000); dir = shared, mode = :readwrite); store_put!("small", fill(0x03, 10); dir = shared, mode = :readwrite)
            r = stage_store(shared, joinpath(dst, "local"); threshold = 1000)
            local_dir = joinpath(dst, "local")
            @test r.copied == 1 && r.linked == 2 && r.bytes == 5000
            @test !islink(store_path(local_dir, "big")) && islink(store_path(local_dir, "small")) && islink(joinpath(local_dir, Teocalli.STORE_MARKER))
            @test store_get("big"; dir = local_dir) == fill(0x07, 5000) && store_get("small"; dir = local_dir) == fill(0x03, 10) && isfile(joinpath(local_dir, Teocalli.STORE_MARKER))
            rm(store_path(shared, "big"))                                                           # the copy does not need the shared file any more
            @test store_get("big"; dir = local_dir) == fill(0x07, 5000)
            @test_throws ArgumentError stage_store(joinpath(dst, "nothing"), joinpath(dst, "x"))
        end end
    end

    @testset "concurrent writers never leave a torn file" begin
        mktempdir() do dir
            store_put!("k", fill(0x00, 400_000); dir, limit = 10^7, mode = :readwrite)
            stop = Threads.Atomic{Bool}(false)
            writers = [Threads.@spawn(for i in 1:60
                store_put!("k", fill(UInt8(w), 400_000); dir, limit = 10^7, mode = :readwrite)
            end) for w in 1:4]
            bad = Threads.Atomic{Int}(0); reads = Threads.Atomic{Int}(0)
            reader = Threads.@spawn while !(stop[] && reads[] >= 20)             # at least 20 reads, whatever the scheduling
                d = store_get("k"; dir)
                (d === nothing || length(d) != 400_000 || any(!=(d[1]), d)) && Threads.atomic_add!(bad, 1)
                Threads.atomic_add!(reads, 1)
            end
            foreach(wait, writers); stop[] = true; wait(reader)
            @test bad[] == 0 && reads[] > 0
            @test sort(readdir(dir)) == [basename(store_path(dir, "k"))]                              # no temporary file is left
        end
    end

    @testset "a build pass, then read-only compute jobs on a staged copy" begin
        cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
        mktempdir() do root; mktempdir() do store
            writer = Job(ConstructorInput(:sphere, [2]), :_store; mode = :write); reader = Job(ConstructorInput(:sphere, [2]), :_store; mode = :read)
            be = LocalBackend(; workers = 1, restart_rss = 0.9, preload = PRELOAD, local_copy_threshold = 100_000)
            s1 = build_store_pass([writer]; store, classes = [cls], backend = be, root)
            @test s1.outcomes[job_id(writer)] == "complete" && isfile(store_path(store, "big")) && isfile(store_path(store, "small")) && isfile(joinpath(store, Teocalli.STORE_MARKER))
            @test read_record(s1.root, job_id(writer))["attempts"][1]["exec"]["store_mode"] == "readwrite"
            s2 = run_batch([reader]; backend = be, classes = [cls], root, store)
            rec = read_record(root, job_id(reader))
            @test s2.outcomes[job_id(reader)] == "complete" && rec["attempts"][1]["exec"]["store_mode"] == "readonly" && rec["attempts"][1]["exec"]["store"] == store && startswith(rec["attempts"][1]["local_store"], get(ENV, "TMPDIR", tempdir()))
            info = rec["result"]
            @test info["big"] == Dict("bytes" => 200_000, "link" => false) && info["small"] == Dict("bytes" => 10, "link" => true)       # large copied, small linked
            @test info["refused"] === true && info["local"] === true && info["mode"] == "readonly"
            @test !any(startswith("teocalli-store-"), readdir(get(ENV, "TMPDIR", tempdir())))        # the worker removed its local copy when it ended
        end end
    end
end
