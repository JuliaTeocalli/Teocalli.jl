# SPDX-License-Identifier: GPL-3.0-or-later
# Threads within a degree. Method: the columns of a differential matrix (the boundaries of the generators of one degree) are independent; they are
# computed by worker tasks that share the memo tables and the interners of the complexes, which take a lock each while `PARALLEL[]` is true (outside a parallel region
# nothing is locked, so a single-threaded run pays nothing).
#
# Determinism: every combination that leaves an evaluation (a column of a matrix, a cocycle, a boundary in an effective complex) is over a *closed* interner, whose ids are fixed by
# the sorted basis, and its coefficients are exact integer sums, which do not depend on the order of the terms; so the matrices, the groups and the cocycles are bit-identical for
# every number of threads. What depends on the schedule is only the numbering inside the open interners of locally effective complexes (first appearance), which no result exposes.
# The tests (test/algebra/parallel.jl) compare matrices and groups for 1, 2, 4 and 8 workers.

"True while worker tasks may be running: the shared tables then lock."
const PARALLEL = Ref(false)
"The number of worker tasks of a parallel region (at most `Threads.nthreads()`); the tests change it."
const PARALLEL_WORKERS = Ref(0)            # 0: Threads.nthreads()
"The smallest number of items worth a parallel region."
const PARALLEL_MIN = Ref(64)
"Guards the caches that live in closures (resolutions, bases, cocycle values, bar data) and the registry of memo tables while workers run."
const SHARED_LOCK = ReentrantLock()
"The number of parallel regions run (for the tests and the measurements)."
const PARALLEL_REGIONS = Threads.Atomic{Int}(0)

"`f()`, under the global cache lock while workers run."
@inline shared(f) = PARALLEL[] ? lock(f, SHARED_LOCK) : f()

"""
    cached(compute, memo, key, lk)

`memo[key]`, computed by `compute()` and stored if absent. While workers run the table is read and written under `lk` but `compute()` runs outside it (two workers may compute the same
value, which is deterministic, and the second store is the same): no lock is held while other shared structures are taken, so no lock order can be reversed. Values are never `nothing`.
"""
function cached(compute, memo::AbstractDict, key, lk::ReentrantLock)
    if PARALLEL[]
        v = lock(() -> get(memo, key, nothing), lk)
        v === nothing || return v
        v = compute()
        lock(() -> (memo[key] = v), lk)
        return v
    end
    v = get(memo, key, nothing)
    v === nothing || return v
    v = compute()
    memo[key] = v
    return v
end

function parallel_workers()
    PARALLEL_WORKERS[] == 0 || return min(PARALLEL_WORKERS[], Threads.nthreads())       # the tests set it
    cfg = ACTIVE_EXEC[]
    return cfg === nothing ? Threads.nthreads() : exec_workers(cfg)                       # the `workers` of the running configuration
end

"""
    parallel_foreach(f, items)

`f(x)` for every `x` in `items`, on worker tasks if there are several threads, enough items, and no region is already running (a nested call runs serially). The first exception raised
by a worker stops the others and is rethrown here. An `InterruptException` (Ctrl-C) in the waiting task stops the workers, which finish the item they are in, and is rethrown after all of them have ended.
"""
function parallel_foreach(f, items::AbstractVector)
    n = length(items)
    nw = parallel_workers()
    if nw <= 1 || n < PARALLEL_MIN[] || PARALLEL[] || WATCH_ENABLED[]
        for x in items
            f(x)
        end
        return nothing
    end
    i0 = firstindex(items) - 1
    next = Threads.Atomic{Int}(0)
    failed = Threads.Atomic{Bool}(false)
    err = Ref{Any}(nothing)
    errlock = ReentrantLock()
    PARALLEL[] = true
    Threads.atomic_add!(PARALLEL_REGIONS, 1)
    interrupt = nothing
    try
        tasks = Task[]
        for _ in 1:nw
            push!(tasks, Threads.@spawn begin
                while !failed[]
                    i = Threads.atomic_add!(next, 1) + 1
                    i > n && break
                    try
                        f(@inbounds items[i0 + i])          # i in 1:n, so i0 + i in eachindex(items) (any first index)
                    catch e
                        failed[] = true
                        lock(errlock) do
                            err[] === nothing && (err[] = e)
                        end
                        break
                    end
                end
            end)
        end
        try
            for t in tasks
                wait(t)
            end
        catch e
            # Ctrl-C reached the task that waits here: stop the workers at their next item and at their next check point, and wait for all of them, so that no task is left running
            e isa InterruptException || rethrow()
            interrupt = e
            failed[] = true
            CANCEL[] = true
            for t in tasks
                try wait(t) catch end
            end
        end
    finally
        PARALLEL[] = false
    end
    interrupt === nothing || throw(interrupt)
    err[] === nothing || throw(err[])
    return nothing
end
