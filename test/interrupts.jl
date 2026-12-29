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
        # Timing on a slow runner (macOS, -O0) is not assumed. The signal is sent only once a worker has started an item (the region's code is compiled and
        # running by then), and sent again if no result has come after a few seconds. The loop is long (4000 items of 0.01 s, about 20 s on two workers), so an
        # interrupt that works ends it long before its end, and one that never arrives shows as finished == 4000 instead of a hang. On macOS the runtime does not
        # always deliver it (apparently it throws at once only into a main thread that waits on I/O, and one parked in the scheduler, as here, never takes
        # it): CI on 2026-12-26 and 2026-12-29, 5 signals over 20 s without effect. That is Julia's, not the region's, so on macOS an interrupt that never
        # arrived is skipped, not failed.
        child = """
        using Teocalli: parallel_foreach, PARALLEL_MIN, PARALLEL, cancel_requested
        Base.exit_on_sigint(false)
        PARALLEL_MIN[] = 4
        active = Threads.Atomic{Int}(0); finished = Threads.Atomic{Int}(0); started = Threads.Atomic{Bool}(false)
        parallel_foreach(1:8) do i; end                     # compiled before the signal can come
        println("ready"); flush(stdout)
        err = try
            parallel_foreach(1:4000) do i
                # "inside" from the first worker to begin an item: no other task may run on the root task's thread, since a SIGINT that comes while that thread
                # idles after a finished task is thrown where there is no handler (fatal on Julia 1.12)
                Threads.atomic_cas!(started, false, true) || (println("inside"); flush(stdout))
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
        @test readline(p) == "inside"
        result = Channel{String}(1)
        @async put!(result, readline(p))
        signals = 0
        while signals < 5 && !isready(result)
            kill(p, Base.SIGINT); signals += 1
            timedwait(() -> isready(result), 5.0)
        end
        out = split(take!(result))
        wait(p)
        @test length(out) == 6 && out[1] == "result"
        @test out[3] == "0"                        # every worker ended
        @test out[5] == "false"                    # the region is closed
        if Sys.isapple() && out[2] == "false" && out[4] == "4000"
            @info "interrupts: none of $signals SIGINTs reached the child (macOS runtime); the interrupt checks are skipped"
            @test_skip out[2] == "true"
            @test_skip 0 < parse(Int, out[4]) < 4000
            @test_skip out[6] == "true"
        else
            @test out[2] == "true"                 # the InterruptException reached the waiting task and was rethrown
            @test 0 < parse(Int, out[4]) < 4000    # some items were done, and the loop did not run to its end
            @test out[6] == "true"                 # the parallel region asked the others to stop
            signals > 1 && @info "interrupts: the child needed $signals SIGINTs"
        end
    end
    @test interruptible() === nothing
    Base.exit_on_sigint(true)
end
