# SPDX-License-Identifier: GPL-3.0-or-later
# Resource budgets: a cooperative limit on wall time and on live Julia heap, checked on the hot paths of the effective-homology code.
# The default limits are 1800 s and 12 GiB per job; a run that passes one stops as `over_budget` with `limit` time or memory.
# Method: cooperative cancellation (the budget is polled, never signalled), as `Pi1.Budget` (src/Pi1/FiniteGroups.jl) does for the pi_1 search; ref: none.

"""
    ResourceBudget(; seconds = 1800.0, bytes = 12 * 2^30, soft = bytes, rss = 0, rss_fraction = 0.85, deadline = nothing)

Limits of one run: wall-clock seconds from the start of the run, live Julia heap in bytes and resident memory. `soft` is the live heap above which the memo tables are shed
(`shed_memos!`: the tables that have paid back least are emptied first) before the run is declared over the memory limit; `soft = bytes` (the default) never sheds: a run that reaches the memory limit stops with `OverBudget(:memory)` at once. Shedding was measured on and off on the memory-bound benchmarks: the reach was the same everywhere, so the default is off ("a memory stop should fail fast, not thrash"). Pass `soft = bytes ÷ 2` to turn it on.

`rss` is the memory limit in bytes (0: none), counted by `memory_measure()` (the physical footprint on macOS, the private usage on Windows, the resident set on Linux): the run stops with `OverBudget(:memory)` at a check point when the resident size of the process is above `rss_fraction * rss`
after one full collection and a release of the free memory to the system. The limit in force is the smaller of `rss` and the cgroup limit of the process (`cgroup_memory_limit`, read on every run: it only
prevents a kill). `deadline` is a time limit in addition to `seconds`: a number of seconds from the start of the run, or a `Dates.DateTime` in UTC; the run stops with `OverBudget(:time)`.

**Method.** Cooperative cancellation at check points; the resident size is what the operating system (and a watchdog) counts, the live heap is only the part of it the collector knows.
"""
Base.@kwdef struct ResourceBudget
    seconds::Float64 = 1800.0
    bytes::Int = 12 * 2^30
    soft::Int = bytes
    rss::Int = 0
    rss_fraction::Float64 = 0.85
    deadline::Union{Nothing,Float64,Dates.DateTime} = nothing
end

"""
    OverBudget(limit, what)

Thrown by `check_budget` when the active budget is exhausted. `limit` is `:time` or `:memory`.
"""
struct OverBudget <: Exception
    limit::Symbol
    what::String
end
Base.showerror(io::IO, e::OverBudget) = print(io, "OverBudget(", e.limit, "): ", e.what)

"""
    Interrupted(what)

Thrown at a check point after `request_cancel!()` (or a Ctrl-C that reached a parallel region). `homotopy_groups` catches it and returns the finished degrees, with the rest marked `:interrupted`.
"""
struct Interrupted <: Exception
    what::String
end
Base.showerror(io::IO, e::Interrupted) = print(io, "Interrupted: ", e.what)

# the cancellation flag: read by every check point (one atomic load), set by `request_cancel!` from any task or thread, and by a parallel region that is interrupted by Ctrl-C
const CANCEL = Threads.Atomic{Bool}(false)

"""
    request_cancel!()

Ask every Teocalli computation running in this process to stop at its next check point (a few milliseconds of work later, in every worker): it returns the finished degrees, the rest `:interrupted`.
Safe to call from a `Timer`, another task or thread. The flag is cleared when a computation has stopped on it (`clear_cancel!()` clears it by hand).

**Method.** Cooperative cancellation through an atomic flag read at the check points of the budget.
"""
request_cancel!() = (CANCEL[] = true; nothing)

# A file whose appearance is a cancellation request, polled by the check points at most every 200 ms (the batch worker names its cancel file here). A task that polls the file
# cannot do it: the timers and the pipes of Julia are served by thread 1, which is the thread running the job, so a task that sleeps or reads waits until the job yields
# (without this poll a compute job in a worker would not see the cancel file until it finished).
const CANCEL_FILE = Ref("")
const CANCEL_FILE_POLLED = Threads.Atomic{Int}(0)
function poll_cancel_file!()
    f = CANCEL_FILE[]
    isempty(f) && return nothing
    t = Int(time_ns() & typemax(Int)); last = CANCEL_FILE_POLLED[]
    t - last < 200_000_000 && return nothing
    Threads.atomic_cas!(CANCEL_FILE_POLLED, last, t) == last || return nothing
    isfile(f) && request_cancel!()
    return nothing
end
"Clear the cancellation flag (a computation that stopped on it has done so already)."
clear_cancel!() = (CANCEL[] = false; nothing)
"Has a cancellation been requested?"
cancel_requested() = CANCEL[]

"""
    interruptible()

Let Ctrl-C raise an `InterruptException` in the running computation, which `homotopy_groups` turns into a partial result, instead of ending Julia. The REPL does this by itself; a script must call
`interruptible()` once at its start (it is `Base.exit_on_sigint(false)`).
"""
interruptible() = (Base.exit_on_sigint(false); nothing)

mutable struct BudgetState
    budget::ResourceBudget
    started_ns::UInt64
    last_sample_ns::UInt64    # when the heap was last read (a reading every few milliseconds; a shared counter per call would bounce between the cores of a parallel region)
    gc_floor::Int          # live bytes just after the last full GC
    gc_post::Int           # ... and after the shedding that followed it
    next_live::Int         # the reading of `gc_live_bytes()` above which the next full collection is forced
    soft_eff::Int          # the soft limit in force: the budget's, raised when what is left after shedding is not memo tables (see `shed_to_soft!`)
    surv::Float64          # the share of the allocated bytes that was still live at the last forced collections (smoothed)
    gc_calls::Int          # the full collections the budget itself forced, and the nanoseconds they took
    gc_ns::Int
    sheds::Int             # the number of times the memo tables were shed, and the bytes they were estimated at
    shed_bytes::Int
    busy::Threads.Atomic{Bool}   # a worker is in the memory section (collection, shedding): the others skip it
    peak_live::Int         # the largest `gc_live_bytes()` reading since the last `reset_peak_live!` (an upper bound of the live heap: it counts garbage not yet collected)
    rss_stop::Int          # the resident size above which the run stops (0: no resident limit), and the largest resident size read since the start
    peak_rss::Int
    deadline_ns::UInt64    # the `time_ns()` at which the deadline falls (0: none)
end

const ACTIVE_BUDGET = Base.ScopedValues.ScopedValue{Union{Nothing,BudgetState}}(nothing)

"""
    with_budget(f, budget::ResourceBudget; started_ns = time_ns())

Run `f()` with `budget` active in this task and in the tasks it spawns. The time limit counts from `started_ns`, so one budget can span the whole
tower. Budgets do not nest: an inner call replaces the outer one.
"""
function with_budget(f, budget::ResourceBudget; started_ns::UInt64 = time_ns())
    limit = rss_limit_in_force(budget.rss)
    rss_stop = limit === nothing ? 0 : round(Int, budget.rss_fraction * limit)
    st = BudgetState(budget, started_ns, 0, 0, 0, budget.soft, budget.soft, 1.0, 0, 0, 0, 0, Threads.Atomic{Bool}(false), 0, rss_stop, 0, deadline_ns(budget.deadline, started_ns))
    return Base.ScopedValues.with(f, ACTIVE_BUDGET => st)
end

"Seconds since the start of the active budget (0.0 if there is none)."
function budget_elapsed()
    st = ACTIVE_BUDGET[]
    st === nothing && return 0.0
    return (time_ns() - st.started_ns) / 1e9
end

"""
    check_budget(what = "")

Throw `OverBudget` if the active budget is exhausted: the time limit on every call, the memory limit every 256th call (live bytes, after one full
GC when the reading passes the level set by the last collection: the soft limit at first, then the point where the heap could have reached the soft limit at the survival
rate seen (a full collection of a multi-GiB heap takes seconds; with garbage made at hundreds of MB/s one per second was most of K3's run). No budget: a single load.
"""
@inline function check_budget(what::AbstractString = "")
    st = ACTIVE_BUDGET[]
    st === nothing && return nothing
    return check_budget_slow(st, what)
end

# a full collection forced by the budget, timed, and the live heap read after it
function forced_gc!(st::BudgetState)
    t = time_ns()
    GC.gc()
    st.gc_ns += time_ns() - t; st.gc_calls += 1
    st.gc_floor = Base.gc_live_bytes()
    return st.gc_floor
end

function check_budget_slow(st::BudgetState, what::AbstractString)
    CANCEL[] || poll_cancel_file!()
    CANCEL[] && throw(Interrupted("a cancellation was requested$(isempty(what) ? "" : " (seen in " * what * ")")"))
    t = time_ns()
    (t - st.started_ns) / 1e9 > st.budget.seconds &&
        throw(OverBudget(:time, "more than $(st.budget.seconds) s$(isempty(what) ? "" : " in " * what)"))
    st.deadline_ns != 0 && t > st.deadline_ns &&
        throw(OverBudget(:time, "the deadline is over$(isempty(what) ? "" : " in " * what)"))
    if t - st.last_sample_ns > 2_000_000
        st.last_sample_ns = t
        live = Base.gc_live_bytes()
        live > st.peak_live && (st.peak_live = live)
        st.rss_stop > 0 && check_rss!(st, what)
        if live > st.next_live && Threads.atomic_cas!(st.busy, false, true) == false
            try
            forced_gc!(st)
            # what was allocated since the last collection and is still live: the survival rate, which sets how long to wait for the next full collection
            alloc = max(live - st.gc_post, 1)
            st.surv = clamp(0.5 * st.surv + 0.5 * clamp((st.gc_floor - st.gc_post) / alloc, 0.01, 1.0), 0.01, 1.0)
            # shedding only below the hard limit: with soft = bytes (the default) a memory stop fails at once instead of evicting memo tables at the hard limit
            st.soft_eff < st.budget.bytes && st.gc_floor > st.soft_eff && shed_to_soft!(st)
            st.gc_floor > st.budget.bytes &&
                throw(OverBudget(:memory, "more than $(st.budget.bytes) bytes live$(isempty(what) ? "" : " in " * what); $(memory_report(st))"))
            st.gc_post = st.gc_floor
            # the next forced collection is due when the live heap could have reached the soft limit at the survival rate seen, but not before 1/16 of the hard limit
            # of allocation and not after the hard limit has been reached by the readings
            room = (st.soft_eff - st.gc_post) / st.surv
            st.next_live = st.gc_post + clamp(isfinite(room) ? round(Int, room) : typemax(Int) ÷ 4, st.budget.bytes ÷ 16, max(st.budget.bytes - st.gc_post, st.budget.bytes ÷ 16))
            finally
                st.busy[] = false
            end
        end
    end
    return nothing
end

# "resident 10.3 GiB, live heap 6.1 GiB, limit ..." for the messages of a memory stop
gib_string(x::Integer) = string(round(x / 2^30; digits = 2), " GiB")
function memory_report(st::BudgetState)
    rss = current_rss()
    return string("resident ", gib_string(rss), " (", memory_measure(), "), live heap ", gib_string(Int(Base.gc_live_bytes())), ", heap limit ", gib_string(st.budget.bytes),
                  st.rss_stop > 0 ? string(", resident limit ", gib_string(st.rss_stop), " (", round(Int, 100 * st.budget.rss_fraction), " % of ", gib_string(round(Int, st.rss_stop / st.budget.rss_fraction)), ")") : "")
end

# The resident check of a memory sample: above the stop level, one full collection and a release of the free memory, then the stop if the resident size is still above it.
# Only one worker does the collection (`busy`); the others go on.
function check_rss!(st::BudgetState, what::AbstractString)
    rss = current_rss()
    rss > st.peak_rss && (st.peak_rss = rss)
    rss > st.rss_stop || return nothing
    Threads.atomic_cas!(st.busy, false, true) == false || return nothing
    try
        forced_gc!(st); trim_memory!()
        rss = current_rss()
        rss > st.peak_rss && (st.peak_rss = rss)
        rss > st.rss_stop &&
            throw(OverBudget(:memory, "the resident size is above the limit$(isempty(what) ? "" : " in " * what); $(memory_report(st))"))
    finally
        st.busy[] = false
    end
    return nothing
end

"""
    budget_peak_rss() -> Int

The largest resident size (bytes) read by the memory checks of the active budget since its start (0 without a budget or without a resident limit).
"""
function budget_peak_rss()
    st = ACTIVE_BUDGET[]
    return st === nothing ? 0 : st.peak_rss
end

"""
    shed_memos!(nbytes) -> Int

Empty memo tables, those that have paid back least first, until about `nbytes` (their own estimate) are released; returns the estimate released. Defined with
`MemoTable` (src/Algebra/Interning.jl). Memo tables are caches: the results do not depend on what they hold.
"""
function shed_memos! end

"""
    compact_memos!(nbytes) -> Int

Repack the short results of the least used memo tables (defined with `MemoTable`, src/Algebra/Interning.jl); returns the estimated bytes released.
"""
function compact_memos! end

# Bring the live heap (just measured after a collection, `st.gc_floor`) first by repacking the least used memo tables, then by shedding them, down to half of the soft limit (so that a full collection is due only after it has grown by half the soft limit again) by shedding memo tables, in rounds (the
# estimate of a table's bytes is lower than its real size: each round asks for more than the one before), reading the live heap after a collection each time.
function shed_to_soft!(st::BudgetState)
    goal = st.soft_eff ÷ 2
    want = st.gc_floor - goal
    if want > 0                                  # first repack what nothing has asked for twice: it keeps the results at a third of the size
        compact_memos!(want)
        forced_gc!(st)
        want = st.gc_floor - goal
    end
    for round in 1:4
        want <= 0 && break
        freed = shed_memos!(want ÷ (round == 1 ? 2 : 1))
        st.sheds += 1; st.shed_bytes += freed
        freed == 0 && break
        forced_gc!(st)
        want = st.gc_floor - goal
    end
    # what is left is not memo tables (interners, matrices, the live computation): shedding more will not help, and a collection per 1/16 of the limit would only waste the
    # run. Raise the soft limit in force to above what is live now, up to the hard limit.
    st.gc_floor > st.soft_eff && (st.soft_eff = min(st.budget.bytes, st.gc_floor + st.budget.bytes ÷ 8))
    return nothing
end

"""
    budget_sheds() -> Tuple{Int,Int}

The number of times the active budget shed the memo tables and the bytes they were estimated at, since its start (0, 0 without a budget).
"""
function budget_sheds()
    st = ACTIVE_BUDGET[]
    return st === nothing ? (0, 0) : (st.sheds, st.shed_bytes)
end

"""
    budget_gc() -> Tuple{Int,Float64}

The number of full collections the active budget forced and the seconds they took, since its start (0, 0.0 without a budget).
"""
function budget_gc()
    st = ACTIVE_BUDGET[]
    return st === nothing ? (0, 0.0) : (st.gc_calls, st.gc_ns / 1e9)
end

"""
    budget_peak_live() -> Int
    reset_peak_live!()

The largest reading of `Base.gc_live_bytes()` (the live heap plus what was allocated since the last collection, so an upper bound) taken by the memory checks
of the active budget since the last reset (0 without a budget). The readings are taken on every 256th `check_budget` call and at every `check_dense_bytes`,
so the value is a lower bound of the largest such reading over the run, and exact enough to rank runs.
"""
function budget_peak_live()
    st = ACTIVE_BUDGET[]
    return st === nothing ? 0 : st.peak_live
end
function reset_peak_live!()
    st = ACTIVE_BUDGET[]
    st === nothing || (st.peak_live = 0)
    return nothing
end

"""
    check_dense_bytes(nbytes, what)

Throw `OverBudget(:memory)` if an allocation of about `nbytes` (a dense matrix and its Smith transforms, which FLINT cannot be interrupted in)
would take the live heap over the limit of the active budget.
"""
function check_dense_bytes(nbytes::Integer, what::AbstractString)
    st = ACTIVE_BUDGET[]
    st === nothing && return nothing
    CANCEL[] && throw(Interrupted("a cancellation was requested (seen in $what)"))
    live = Base.gc_live_bytes()
    live > st.peak_live && (st.peak_live = live)
    if live + nbytes > st.budget.bytes
        GC.gc()
        st.gc_floor = Base.gc_live_bytes()
        st.gc_floor + nbytes > st.budget.bytes &&
            throw(OverBudget(:memory, "$what needs about $nbytes bytes, $(st.budget.bytes - st.gc_floor) available; $(memory_report(st))"))
    end
    if st.rss_stop > 0                           # the dense matrices and their Smith transforms live in FLINT, outside the collector: count them on top of the resident size
        rss = current_rss()
        rss > st.peak_rss && (st.peak_rss = rss)
        if rss + nbytes > st.rss_stop
            GC.gc(); trim_memory!()
            rss = current_rss()
            rss + nbytes > st.rss_stop &&
                throw(OverBudget(:memory, "$what needs about $nbytes bytes on top of the resident size; $(memory_report(st))"))
        end
    end
    return nothing
end

# The census of the profiler walks the objects reachable from the result of a run. A stage whose construction or whose first homology is cut short by
# `OverBudget` is not reachable from the result, so the code that builds stages passes them through `watch!`, which keeps them reachable (only while
# `WATCH_ENABLED[]`, which the profiler sets; otherwise it is a no-op returning its argument).
const WATCH_ENABLED = Ref(false)
const WATCHED = Any[]
@inline watch!(x) = (WATCH_ENABLED[] && push!(WATCHED, x); x)
# While `WATCH_ENABLED[]`, every memo table and interner registers itself (weakly) with its owner's name, so that the profiler can total them per owner.
const WATCHED_MEMOS = WeakRef[]
const WATCHED_INTERNERS = WeakRef[]

"""
    os_release_pretty_name(text) -> Union{String,Nothing}

The value of `PRETTY_NAME` in the text of an `/etc/os-release` file (`KEY=value` lines; the value may be in double or single quotes; a backslash escapes a quote, a backslash, a dollar sign or a backtick inside double quotes), or
`nothing` if the key is absent or empty.
"""
function os_release_pretty_name(text::AbstractString)
    m = match(r"^PRETTY_NAME=(.*)$"m, text)
    m === nothing && return nothing
    v = String(strip(m.captures[1]))
    if length(v) >= 2 && (first(v) == '"' || first(v) == '\'') && last(v) == first(v)
        v = String(chop(v; head = 1, tail = 1))
        v = replace(v, r"\\([\"\\$`])" => s"\1")
    end
    return isempty(v) ? nothing : v
end

"""
    linux_os_string(release_text, kernel) -> String

The `os` field on Linux: `"<PRETTY_NAME> (Linux <kernel>)"`, for example `"Ubuntu 24.04.1 LTS (Linux 6.8.0)"`. `release_text` is the text of `/etc/os-release` (`nothing` if it
could not be read) and `kernel` the output of `uname -r` (empty if it could not be read): a missing `PRETTY_NAME` gives `"unknown"`, a missing kernel `"(Linux unknown)"`.
"""
function linux_os_string(release_text::Union{Nothing,AbstractString}, kernel::AbstractString)
    pretty = release_text === nothing ? nothing : os_release_pretty_name(release_text)
    pretty === nothing && return "unknown"
    return string(pretty, " (Linux ", isempty(kernel) ? "unknown" : kernel, ")")
end

"""
    machine_info() -> Dict{String,Any}

The machine as `{"cpu", "ram", "os"}`, the same object that is recorded as the provenance of the reference data: the cpu model (`Sys.cpu_info`), the memory in GiB rounded to the nearest
integer (`Sys.total_memory`, as `"64 GiB"`) and the operating system: on macOS `"macOS <sw_vers -productVersion> (Darwin <uname -r>)"`, on Linux `linux_os_string` (PRETTY_NAME of
`/etc/os-release` and `uname -r`), elsewhere `string(Sys.KERNEL)`. The host name is not read. It never throws: a field that cannot be read is `"unknown"`.
"""
function machine_info()
    cmd(c) = try String(strip(readchomp(c))) catch; "" end
    cpu = try
        m = String(strip(Sys.cpu_info()[1].model))
        isempty(m) ? "unknown" : m
    catch
        "unknown"
    end
    ram = try
        string(floor(Int, Sys.total_memory() / 2^30 + 0.5), " GiB")
    catch
        "unknown"
    end
    os = try
        if Sys.isapple()
            version = cmd(`sw_vers -productVersion`)
            kernel = cmd(`uname -r`)
            isempty(version) ? "unknown" : string("macOS ", version, " (Darwin ", isempty(kernel) ? "unknown" : kernel, ")")
        elseif Sys.islinux()
            text = try read("/etc/os-release", String) catch; nothing end
            linux_os_string(text, cmd(`uname -r`))
        else
            string(Sys.KERNEL)
        end
    catch
        "unknown"
    end
    return Dict{String,Any}("cpu" => cpu, "ram" => ram, "os" => isempty(os) ? "unknown" : os)
end

"""
    teocalli_provenance() -> Dict{String,Any}

The package commit (`-dirty` appended if the working tree is not clean, `unknown` without git), the Julia version, the date (local time with its UTC offset) and the machine
(`machine_info()`: cpu, ram, os; no host name is recorded) and the `memory_measure()` that the peak sizes of the run are in.
"""
function teocalli_provenance()
    dir = dirname(@__DIR__)
    commit = try
        c = readchomp(pipeline(`git -C $dir rev-parse --short=12 HEAD`; stderr = devnull))   # an installed package has no .git: no "fatal: not a git repository" line
        dirty = !isempty(readchomp(pipeline(`git -C $dir status --porcelain`; stderr = devnull)))
        dirty ? c * "-dirty" : c
    catch
        "unknown"
    end
    return Dict{String,Any}("teocalli_commit" => commit, "julia" => string(VERSION),
                            "date" => Libc.strftime("%Y-%m-%dT%H:%M:%S%z", time()), "machine" => machine_info(), "memory_measure" => memory_measure())
end
