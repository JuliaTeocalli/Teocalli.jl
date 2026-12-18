# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: cancellation and interrupts: the flag at the check points, partial results, several workers, Ctrl-C in a parallel region.
using Test
using Teocalli
using Teocalli: ResourceBudget, Interrupted, with_budget, check_budget, check_dense_bytes, request_cancel!, clear_cancel!, cancel_requested, homotopy_groups, homotopy_group,
    homotopy_dict, sphere, parallel_foreach, PARALLEL_MIN, PARALLEL_WORKERS, PARALLEL_REGIONS, PARALLEL, ExecutionConfig, with_fields, interruptible

@testset "interrupts" begin
    clear_cancel!()
    # the flag is read by the check points of a budget, and by nothing else
    @test !cancel_requested() && check_budget("no flag") === nothing
    request_cancel!()
    @test cancel_requested()
    @test check_budget("without a budget") === nothing
    e = try; with_budget(() -> check_budget("a test"), ResourceBudget()); nothing; catch ex; ex; end
    @test e isa Interrupted && occursin("a test", e.what) && occursin("Interrupted", sprint(showerror, e))
    e = try; with_budget(() -> check_dense_bytes(10, "a matrix"), ResourceBudget()); nothing; catch ex; ex; end
    @test e isa Interrupted
    clear_cancel!()
    @test with_budget(() -> check_budget("again"), ResourceBudget()) === nothing

    base = homotopy_groups(sphere(3), 5)
    @test all(d -> d.status === :computed, base.degrees)

    # a cancellation between two degrees: the finished degrees are kept, the rest is interrupted, and the flag is cleared at the end of the run
    r = homotopy_groups(sphere(3), 5; on_degree = d -> d.k == 3 && request_cancel!())
    @test [d.status for d in r.degrees] == [:computed, :computed, :interrupted, :interrupted]
    @test [homotopy_group(r, k) for k in 2:3] == [homotopy_group(base, k) for k in 2:3]
    @test homotopy_group(r, 4) === nothing && occursin("cancellation", r.degrees[3].reason) && occursin("interrupted", r.degrees[4].reason)
    @test !cancel_requested()
    @test [v["status"] for (_, v) in sort(collect(homotopy_dict(r)["degrees"]); by = first)] == ["computed", "computed", "interrupted", "interrupted"]
    @test all(d -> d.status === :computed, homotopy_groups(sphere(3), 3).degrees)        # a later run is not affected

    # several workers: a timer cancels a run that has parallel regions in it; what finished is right, what did not is interrupted, nothing runs on
    old = (PARALLEL_MIN[], PARALLEL_WORKERS[])
    PARALLEL_MIN[] = 4; PARALLEL_WORKERS[] = 0
    try
        regions0 = PARALLEL_REGIONS[]
        base2 = homotopy_groups(sphere(2), 4)
        t = Timer(1.0) do _; request_cancel!(); end
        r = homotopy_groups(sphere(2), 14; exec = with_fields(ExecutionConfig(); workers = Threads.nthreads()))
        close(t)
        sts = [d.status for d in r.degrees]
        k0 = findfirst(==(:interrupted), sts)
        @test k0 !== nothing && all(==(:interrupted), sts[k0:end]) && all(==(:computed), sts[1:k0 - 1])
        @test all(homotopy_group(r, k) == homotopy_group(base2, k) for k in 2:min(4, k0 - 1))   # (the degrees before the first interruption)
        Threads.nthreads() > 1 && @test PARALLEL_REGIONS[] > regions0
        @test !PARALLEL[] && !cancel_requested()
    finally
        PARALLEL_MIN[], PARALLEL_WORKERS[] = old
    end

    # Ctrl-C reaches the task that waits for the workers of a parallel region: the workers stop, all of them have ended when the call returns, the InterruptException is rethrown.
    # A real SIGINT to a child process whose root task waits in the region (throwing into a running task with `schedule(t, e; error = true)` instead is what the Julia
    # manual calls incorrect: it can corrupt the scheduler). POSIX only: Windows has no SIGINT to send to another process.
    if !Sys.iswindows()
        child = """
        using Teocalli: parallel_foreach, PARALLEL_MIN, PARALLEL, cancel_requested
        Base.exit_on_sigint(false)
        PARALLEL_MIN[] = 4
        active = Threads.Atomic{Int}(0); finished = Threads.Atomic{Int}(0)
        parallel_foreach(1:8) do i; end                     # compiled before the signal can come
        println("ready"); flush(stdout)
        err = try
            parallel_foreach(1:400) do i
                Threads.atomic_add!(active, 1)
                try
                    sleep(0.01)
                    Threads.atomic_add!(finished, 1)
                finally
                    Threads.atomic_add!(active, -1)
                end
            end
            nothing
        catch ex
            ex
        end
        println("result ", err isa InterruptException, " ", active[], " ", finished[], " ", PARALLEL[], " ", cancel_requested()); flush(stdout)
        """
        cmd = `$(Base.julia_cmd()) --startup-file=no --project=$(Base.active_project()) -t 2 -e $child`
        p = open(pipeline(cmd; stderr = devnull), "r")
        @test readline(p) == "ready"
        sleep(0.5)
        kill(p, Base.SIGINT)
        out = split(readline(p))
        wait(p)
        @test length(out) == 6 && out[1] == "result"
        @test out[2] == "true"                                                     # the InterruptException reached the waiting task and was rethrown
        @test out[3] == "0" && 0 < parse(Int, out[4]) < 400 && out[5] == "false"   # every worker ended, some items were done, the region is closed
        @test out[6] == "true"                                                     # the parallel region asked the others to stop
    end
    @test interruptible() === nothing
    Base.exit_on_sigint(true)
end
