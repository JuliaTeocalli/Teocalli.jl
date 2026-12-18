# SPDX-License-Identifier: GPL-3.0-or-later
# Progress lines and hints for a person at a terminal:one line per degree once a run has taken a few seconds (what is being computed, the elapsed time, the resident and heap memory),
# one hint if Julia has one thread and the run is long, readable stops. Method: lines on `stderr` (or the given `io`), nothing when `verbose = false`; ref: none.

"The seconds a run takes before it shows progress."
const PROGRESS_DELAY = Ref(2.0)
"The seconds a one-thread run takes before it prints the hint about `julia -t auto`."
const THREAD_HINT_DELAY = Ref(30.0)
const THREAD_HINT_SHOWN = Ref(false)

mutable struct Progress
    io::IO
    enabled::Bool
    started_ns::UInt64
    delay::Float64
    printed::Bool                  # has the line of the degree in progress been printed
end
Progress(io::IO, enabled::Bool, started_ns::UInt64) = Progress(io, enabled, started_ns, PROGRESS_DELAY[], false)

progress_elapsed(p::Progress) = (time_ns() - p.started_ns) / 1e9

# "2.1 GiB footprint, 0.4 GiB heap" (footprint on macOS, private on Windows, resident on Linux)
"The word for the number `current_rss` returns, in a progress line: `footprint` (macOS), `private` (Windows), `resident` (Linux)."
memory_label() = Sys.isapple() ? "footprint" : Sys.iswindows() ? "private" : "resident"
memory_string() = string(round(current_rss() / 2^30; digits = 1), " GiB ", memory_label(), ", ", round(Base.gc_live_bytes() / 2^30; digits = 1), " GiB heap")
time_string(s::Real) = s < 100 ? string(round(s; digits = 1), " s") : s < 7200 ? string(round(s / 60; digits = 1), " min") : string(round(s / 3600; digits = 1), " h")

"""
    progress_line!(p, text; force = false)

Print `text` with the elapsed time and the memory, if progress is on and the run has taken `p.delay` seconds (or `force`). The first line of a one-thread run that has taken
`THREAD_HINT_DELAY` seconds is followed, once per session, by the hint to start Julia with more threads. Returns whether a line was printed.
"""
function progress_line!(p::Progress, text::AbstractString; force::Bool = false, threads::Integer = Threads.nthreads())
    p.enabled || return false
    el = progress_elapsed(p)
    (force || el >= p.delay) || return false
    println(p.io, "Teocalli: ", text, " [", time_string(el), "; ", memory_string(), "]")
    if threads == 1 && el >= THREAD_HINT_DELAY[] && !THREAD_HINT_SHOWN[]
        THREAD_HINT_SHOWN[] = true
        println(p.io, "Teocalli: Julia was started with one thread; start it with `julia -t auto` to use all the cores.")
    end
    p.printed = true
    return true
end
