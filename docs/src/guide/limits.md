# [Limits, interrupts and long runs](@id guide-limits)

```@meta
CurrentModule = Teocalli
```

Computing homotopy groups is expensive: the memory of the Whitehead tower grows quickly with the degree. Teocalli is built so that a run on a personal computer ends cleanly, keeps what it finished, and says what stopped it.

## What to expect

- **The first call of a session compiles.** Julia compiles the code a computation needs when it first runs. The first result of a session is slower than the next ones, by seconds for small examples. The time is not part of the computation and does not grow with the degree.
- **Defaults suit a personal computer.** With no configuration a run may use up to 40 % of the physical memory, uses the Julia threads it is given, and has no time limit. Start Julia with several threads (`julia -t 4`) to let a degree use them; the result does not depend on the number of threads.
- **Nothing is guessed.** A degree that does not finish is reported as such, with the limit that stopped it.

## Memory and time limits

[`ExecutionConfig`](@ref) holds every resource and performance setting of a run in one value, passed as the keyword `exec`.

```jldoctest limits
julia> using Teocalli

julia> using Teocalli: ExecutionConfig

julia> cfg = ExecutionConfig(; memory = 4 * Teocalli.GiB, seconds = 600);

julia> cfg.memory == 4 * 2^30 && cfg.seconds == 600
true
```

| Setting | Meaning |
|:--|:--|
| `memory` | The most memory a run may use, counted as the operating system counts the process: the physical footprint on macOS, the private usage on Windows, the resident set on Linux. It is lowered to the memory limit of the container, if there is one. |
| `seconds` | The most wall-clock time of a run. |
| `workers` | The number of tasks of a parallel region, at most the number of Julia threads. |
| `memo_shedding` | How early the memo tables are emptied when memory runs short (`:early`, `:near_limit`, `:off`). |
| `store`, `store_limit`, `store_mode` | The directory of saved data, its size limit, and whether it may be written. |
| `coset_limit`, `cover_limit` | The most live cosets of the enumeration of a fundamental group, and the most simplices of a cover on which a tower starts; see [Finite fundamental group](@ref guide-covers). |

A run stops at a *check point*, a few milliseconds of work apart, never in the middle of a library call that cannot be interrupted: before a large dense matrix is built, its memory is estimated and the run stops if it would not fit. The degrees finished before the stop are kept, the degree that was running is `over_budget` with its `limit` (`:memory` or `:time`), and the degrees after it are `not_computed`.

[`set_default_execution!`](@ref)`(cfg)` uses `cfg` for every computation of a session that is not given an `exec`; `reset_default_execution!()` goes back to the default. [`ResourceBudget`](@ref) is the lower-level form: wall-clock seconds, live heap and resident memory.

!!! tip "Start Julia with a heap hint"
    The configuration gives the memory in `cfg.gc_hint` as the `--heap-size-hint` to start Julia with. With the hint, Julia's garbage collector works to stay under the limit instead of finding out too late.

## Interrupts

Ctrl-C in the REPL stops the running computation at its next check point and returns what was finished, with the remaining degrees marked `interrupted`. A script must call [`interruptible`](@ref)`()` once at its start to get the same behaviour; otherwise Ctrl-C ends Julia. [`request_cancel!`](@ref)`()` asks every running computation of the process to stop in the same way, from a timer or another task.

The result of an interrupted run is a valid result: its finished degrees are exactly those an uninterrupted run gives.

## Progress and partial results

`verbose = true` (the default) prints one progress line to the standard error stream, updated as degrees finish, with the elapsed time and the memory in use. The keyword `on_degree = f` calls `f` with each degree as it is finished, so that a long run can save its results as it goes:

```julia
homotopy_groups(sphere(2), 8; on_degree = d -> println("π_", d.k, " finished: ", d.status))
```

## After a stop

Raise `memory`, lower the degree, or move the run to a larger machine; see [Many jobs and clusters](@ref guide-clusters). For Eilenberg–MacLane homology, `Teocalli.em_stop_advice` (not exported) says which choices (the split into factors, the saved data) bear on the memory that a stopped run needed.
