# SPDX-License-Identifier: GPL-3.0-or-later
# Execution configuration: every resource and performance setting of a run in one immutable value, `ExecutionConfig`, passed as `exec = ...` to an invariant or set
# for a session. `ExecutionConfig()` suits a personal computer; `ExecutionConfig(:cluster)` reads the allocation of the scheduler (Slurm first). Nothing switches by itself.
# Method: one configuration object read at the start of a run (precedence: an explicit low-level keyword, then `exec`, then the session default); ref: Slurm documentation,
# sbatch(1) "OUTPUT ENVIRONMENT VARIABLES" (SLURM_CPUS_PER_TASK, SLURM_MEM_PER_NODE, SLURM_MEM_PER_CPU, SLURM_JOB_END_TIME).

"One kibibyte, mebibyte, gibibyte in bytes, for `ExecutionConfig(:cluster; memory = 200GiB)`."
const KiB = 2^10
const MiB = 2^20
const GiB = 2^30

"""
    to_dict(x)

The canonical form of a result or a configuration: a `Dict{String,Any}` of strings, numbers, arrays and dictionaries, which does not depend on the machine, the number of workers or
the order of the computation (the cost and the provenance of one run are added with `run = true` where they exist). Identical inputs give identical dictionaries.
"""
function to_dict end

"""
    ExecutionConfig(source = :default; overrides...)

All the resource and performance settings of a run. `ExecutionConfig()` is for a personal computer; `ExecutionConfig(:cluster)` reads the scheduler's allocation from the environment (Slurm:
`SLURM_CPUS_PER_TASK`, `SLURM_MEM_PER_NODE` or `SLURM_MEM_PER_CPU`, `SLURM_JOB_END_TIME`; the cgroup limit if there is no Slurm memory). Any field can be overridden by keyword:
`ExecutionConfig(:cluster; memory = 200GiB)`.

| field | `ExecutionConfig()` | `ExecutionConfig(:cluster)` |
|---|---|---|
| `memory` | `memory_share` (0.4) of the physical memory | 0.85 of the job's allocation |
| `memory_fraction` | 0.85 | 0.85 |
| `workers` | `Threads.nthreads()` | the allocated CPUs, at most `Threads.nthreads()` |
| `seconds` | none (`Inf`) | none |
| `deadline` | none | the job's end time less `deadline_margin` seconds (none if the scheduler gives no end time) |
| `memo_shedding` | `:early` (memo tables shed from half the memory) | `:near_limit` (from 0.85 of it) |
| `store`, `store_limit` | the local scratch directory (`cache_dir()`), 4 GiB | the same (a batch points `store` at a shared store) |
| `store_mode` | `:readwrite` | `:readwrite` (`:readonly` for the compute jobs of a batch: `store_put!` refuses) |
| `saved_em_data` | `false` | `false` |
| `store_verify` | `:sampled` | `:sampled` |
| `gc_hint` | none | the `--heap-size-hint` to start Julia with: `memory` |
| `coset_limit` | ``2^{20}`` | ``2^{20}`` |
| `cover_limit` | 250 000 | 250 000 |

The fields mean the following.
- `memory` bounds the memory of the process (and the live heap) as `memory_measure()` counts it: the physical footprint on macOS, the private usage on Windows, and the resident set on Linux. (The resident size and the working set omit compressed or trimmed pages, so a budget on them fires late on small machines.) A run stops with `over_budget(memory)` when that size, after a collection, passes `memory_fraction * memory`. `memory` is first reduced to the cgroup limit of the process if that is smaller.
- `seconds` and `deadline` bound the time.
- `workers` is the number of tasks of a parallel region. It cannot exceed the Julia threads.
- `memo_shedding` says how early the memo tables are emptied under memory pressure (`:off` never).
- `coset_limit` is the most live cosets of the Todd-Coxeter enumeration of a fundamental group (`universal_cover`). Past it the group is reported as not enumerated.
- `cover_limit` is the most simplices of a universal cover on which `homotopy_groups` starts the tower. A larger cover is reported, not run.
- `notes` records what the constructor found, for example that Slurm gave no end time.

**Method.** One immutable configuration read at the start of a run.

**Reference.** sbatch(1), OUTPUT ENVIRONMENT VARIABLES.
"""
struct ExecutionConfig
    source::Symbol
    memory::Int
    memory_fraction::Float64
    workers::Int
    seconds::Float64
    deadline::Union{Nothing,Float64,Dates.DateTime}
    memo_shedding::Symbol
    store::Union{Nothing,String}
    store_limit::Int
    store_mode::Symbol
    saved_em_data::Bool
    store_verify::Symbol
    gc_hint::Union{Nothing,Int}
    coset_limit::Int
    cover_limit::Int
    notes::Vector{String}
end

const EXEC_FIELDS = (:memory, :memory_fraction, :workers, :seconds, :deadline, :memo_shedding, :store, :store_limit, :store_mode, :saved_em_data, :store_verify, :gc_hint, :coset_limit, :cover_limit, :notes)
const DEFAULT_COSET_LIMIT = 2^20
const DEFAULT_COVER_LIMIT = 250_000
const DEFAULT_MEMORY_SHARE = 0.4
const DEFAULT_STORE_LIMIT = 4 * GiB
const SCHEDULER_VARIABLES = ("SLURM_JOB_ID", "PBS_JOBID", "LSB_JOBID")

# the first integer of a Slurm count such as "32", "32(x2)" or "16,16"
function slurm_count(x::Union{Nothing,AbstractString})
    x === nothing && return nothing
    m = match(r"^\s*(\d+)", x)
    return m === nothing ? nothing : parse(Int, m.captures[1])
end

"What the scheduler of this environment allows: `(cpus, memory_bytes, end_time, notes)`, each `nothing` when it says nothing."
function slurm_allocation(env::AbstractDict = ENV)
    notes = String[]
    cpus = slurm_count(get(env, "SLURM_CPUS_PER_TASK", nothing))
    cpus === nothing && (cpus = slurm_count(get(env, "SLURM_CPUS_ON_NODE", nothing)))
    mem = nothing
    node = slurm_count(get(env, "SLURM_MEM_PER_NODE", nothing))
    per_cpu = slurm_count(get(env, "SLURM_MEM_PER_CPU", nothing))
    if node !== nothing
        mem = node * MiB                                       # Slurm counts memory in MiB
    elseif per_cpu !== nothing
        mem = per_cpu * MiB * something(cpus, 1)
    end
    endt = get(env, "SLURM_JOB_END_TIME", nothing)
    endt = endt === nothing ? nothing : tryparse(Float64, endt)
    endt === nothing && push!(notes, "the scheduler gave no end time (SLURM_JOB_END_TIME): no deadline")
    return (; cpus, memory = mem, end_time = endt, notes)
end

"Is a batch scheduler's job in this environment? (the variable that says so, or `nothing`)"
function scheduler_in_environment(env::AbstractDict = ENV)
    for v in SCHEDULER_VARIABLES
        haskey(env, v) && return v
    end
    return nothing
end

function exec_defaults(source::Symbol, env::AbstractDict, deadline_margin::Real, cgroup)
    total = Int(Sys.total_memory())
    if source === :default
        mem = effective_memory_limit(; share = DEFAULT_MEMORY_SHARE, total, cgroup)
        return (; memory = mem, memory_fraction = 0.85, workers = Threads.nthreads(), seconds = Inf, deadline = nothing, memo_shedding = :early,
                store = nothing, store_limit = DEFAULT_STORE_LIMIT, store_mode = :readwrite, saved_em_data = false, store_verify = :sampled, gc_hint = nothing, coset_limit = DEFAULT_COSET_LIMIT, cover_limit = DEFAULT_COVER_LIMIT, notes = String[])
    elseif source === :cluster
        a = slurm_allocation(env)
        alloc = a.memory
        notes = copy(a.notes)
        if alloc === nothing
            alloc = cgroup === nothing ? total : Int(cgroup)
            push!(notes, "no Slurm memory in the environment: the allocation is $(cgroup === nothing ? "the physical memory" : "the cgroup limit")")
        end
        mem = round(Int, 0.85 * alloc)
        workers = min(something(a.cpus, Threads.nthreads()), Threads.nthreads())
        a.cpus !== nothing && a.cpus > Threads.nthreads() &&
            push!(notes, "the allocation has $(a.cpus) CPUs but Julia was started with $(Threads.nthreads()) threads: start it with -t $(a.cpus)")
        deadline = a.end_time === nothing ? nothing : Dates.unix2datetime(a.end_time - deadline_margin)
        return (; memory = mem, memory_fraction = 0.85, workers, seconds = Inf, deadline, memo_shedding = :near_limit,
                store = nothing, store_limit = DEFAULT_STORE_LIMIT, store_mode = :readwrite, saved_em_data = false, store_verify = :sampled, gc_hint = mem, coset_limit = DEFAULT_COSET_LIMIT, cover_limit = DEFAULT_COVER_LIMIT, notes)
    end
    throw(ArgumentError("ExecutionConfig: source $(repr(source)) is not :default or :cluster"))
end

function ExecutionConfig(source::Symbol = :default; env::AbstractDict = ENV, deadline_margin::Real = 120.0, cgroup = cgroup_memory_limit(), overrides...)
    bad = [k for (k, _) in overrides if !(k in EXEC_FIELDS)]
    isempty(bad) || throw(ArgumentError("ExecutionConfig: unknown field $(join(bad, ", ")); the fields are $(join(EXEC_FIELDS, ", "))"))
    v = exec_defaults(source, env, deadline_margin, cgroup)
    v = merge(v, NamedTuple(overrides))
    v.memo_shedding in (:off, :early, :near_limit) || throw(ArgumentError("ExecutionConfig: memo_shedding $(repr(v.memo_shedding)) is not :off, :early or :near_limit"))
    v.store_mode in (:readwrite, :readonly) || throw(ArgumentError("ExecutionConfig: store_mode $(repr(v.store_mode)) is not :readwrite or :readonly"))
    v.store_verify in (:sampled, :all, :off) || throw(ArgumentError("ExecutionConfig: store_verify $(repr(v.store_verify)) is not :sampled, :all or :off"))
    v.saved_em_data isa Bool || throw(ArgumentError("ExecutionConfig: saved_em_data $(repr(v.saved_em_data)) is not a Bool"))
    (v.coset_limit isa Integer && v.coset_limit >= 1) || throw(ArgumentError("ExecutionConfig: coset_limit = $(v.coset_limit) should be an integer at least 1"))
    (v.cover_limit isa Integer && v.cover_limit >= 1) || throw(ArgumentError("ExecutionConfig: cover_limit = $(v.cover_limit) should be an integer at least 1"))
    v.workers >= 1 || throw(ArgumentError("ExecutionConfig: workers = $(v.workers) should be at least 1"))
    v.memory > 0 || throw(ArgumentError("ExecutionConfig: memory = $(v.memory) should be positive"))
    0 < v.memory_fraction <= 1 || throw(ArgumentError("ExecutionConfig: memory_fraction = $(v.memory_fraction) should be in (0, 1]"))
    return ExecutionConfig(source, Int(v.memory), Float64(v.memory_fraction), Int(v.workers), Float64(v.seconds), v.deadline, v.memo_shedding,
                           v.store === nothing ? nothing : String(v.store), Int(v.store_limit), v.store_mode, v.saved_em_data, v.store_verify, v.gc_hint === nothing ? nothing : Int(v.gc_hint), Int(v.coset_limit), Int(v.cover_limit), String[v.notes...])
end

"A copy of `cfg` with the fields in `overrides` replaced."
function with_fields(cfg::ExecutionConfig; overrides...)
    bad = [k for (k, _) in overrides if !(k in EXEC_FIELDS)]
    isempty(bad) || throw(ArgumentError("ExecutionConfig: unknown field $(join(bad, ", "))"))
    v = merge(NamedTuple{(:source, EXEC_FIELDS...)}(Tuple(getfield(cfg, f) for f in (:source, EXEC_FIELDS...))), NamedTuple(overrides))
    return ExecutionConfig(v.source, Int(v.memory), Float64(v.memory_fraction), Int(v.workers), Float64(v.seconds), v.deadline, v.memo_shedding, v.store, Int(v.store_limit), v.store_mode, v.saved_em_data, v.store_verify, v.gc_hint, Int(v.coset_limit), Int(v.cover_limit), String[v.notes...])
end

Base.:(==)(a::ExecutionConfig, b::ExecutionConfig) = all(getfield(a, f) == getfield(b, f) for f in fieldnames(ExecutionConfig))
Base.hash(a::ExecutionConfig, h::UInt) = hash(Tuple(getfield(a, f) for f in fieldnames(ExecutionConfig)), hash(:ExecutionConfig, h))

"""
    to_dict(cfg::ExecutionConfig) -> Dict{String,Any}

The configuration as plain values: sizes in bytes, the deadline as an ISO date in UTC (or `null`), `Inf` seconds as `null`.
"""
function to_dict(c::ExecutionConfig)
    return Dict{String,Any}("source" => String(c.source), "memory_bytes" => c.memory, "memory_fraction" => c.memory_fraction, "workers" => c.workers,
                            "seconds" => isfinite(c.seconds) ? c.seconds : nothing,
                            "deadline" => c.deadline === nothing ? nothing : c.deadline isa Dates.DateTime ? string(c.deadline, "Z") : c.deadline,
                            "memo_shedding" => String(c.memo_shedding), "store" => c.store, "store_limit_bytes" => c.store_limit, "store_mode" => String(c.store_mode),
                            "saved_em_data" => c.saved_em_data, "store_verify" => String(c.store_verify),
                            "gc_hint_bytes" => c.gc_hint, "coset_limit" => c.coset_limit, "cover_limit" => c.cover_limit, "notes" => copy(c.notes))
end

"""
    ExecutionConfig(d::AbstractDict)

The configuration that `to_dict(cfg)` describes (keys as strings or symbols; also what `JSON.parse` gives): `ExecutionConfig(to_dict(cfg)) == cfg`. This is how a batch controller hands a
configuration to a worker process. Unknown keys are an error.
"""
function ExecutionConfig(d::AbstractDict)
    g = Dict{String,Any}(String(k) => v for (k, v) in d)
    known = ("source", "memory_bytes", "memory_fraction", "workers", "seconds", "deadline", "memo_shedding", "store", "store_limit_bytes", "store_mode", "saved_em_data", "store_verify", "gc_hint_bytes", "coset_limit", "cover_limit", "notes")
    bad = [k for k in keys(g) if !(k in known)]
    isempty(bad) || throw(ArgumentError("ExecutionConfig: unknown key $(join(sort!(bad), ", ")) in the dictionary"))
    for k in ("source", "memory_bytes", "memory_fraction", "workers", "memo_shedding", "store_limit_bytes")
        haskey(g, k) || throw(ArgumentError("ExecutionConfig: the dictionary has no key $k"))
    end
    dl = get(g, "deadline", nothing)
    deadline = dl === nothing ? nothing : dl isa AbstractString ? Dates.DateTime(endswith(dl, "Z") ? chop(dl) : dl) : Float64(dl)
    secs = get(g, "seconds", nothing)
    gh = get(g, "gc_hint_bytes", nothing)
    st = get(g, "store", nothing)
    return ExecutionConfig(Symbol(g["source"]), Int(g["memory_bytes"]), Float64(g["memory_fraction"]), Int(g["workers"]), secs === nothing ? Inf : Float64(secs), deadline,
                           Symbol(g["memo_shedding"]), st === nothing ? nothing : String(st), Int(g["store_limit_bytes"]), Symbol(get(g, "store_mode", "readwrite")),
                           Bool(get(g, "saved_em_data", false)), Symbol(get(g, "store_verify", "sampled")),
                           gh === nothing ? nothing : Int(gh), Int(get(g, "coset_limit", DEFAULT_COSET_LIMIT)), Int(get(g, "cover_limit", DEFAULT_COVER_LIMIT)),
                           String[String(x) for x in get(g, "notes", String[])])
end

function Base.show(io::IO, c::ExecutionConfig)
    print(io, "ExecutionConfig(:", c.source, "; memory = ", round(c.memory / GiB; digits = 2), " GiB, workers = ", c.workers,
          isfinite(c.seconds) ? string(", seconds = ", c.seconds) : "", c.deadline === nothing ? "" : string(", deadline = ", c.deadline), ", memo_shedding = :", c.memo_shedding, ")")
end
function Base.show(io::IO, ::MIME"text/plain", c::ExecutionConfig)
    println(io, "ExecutionConfig (", c.source === :cluster ? "cluster: read from the scheduler's allocation" : "default: for a personal computer", ")")
    println(io, "  memory         ", round(c.memory / GiB; digits = 2), " GiB; a run stops at ", round(c.memory_fraction * c.memory / GiB; digits = 2), " GiB ", memory_label(), " (", memory_measure(), ")")
    println(io, "  workers        ", c.workers, " of ", Threads.nthreads(), " Julia threads")
    println(io, "  time           ", isfinite(c.seconds) ? string(c.seconds, " s") : "no limit", c.deadline === nothing ? "" : string(", deadline ", c.deadline, " UTC"))
    println(io, "  memo shedding  ", c.memo_shedding)
    println(io, "  store          ", c.store === nothing ? "the local scratch directory" : c.store, ", at most ", round(c.store_limit / GiB; digits = 2), " GiB", c.store_mode === :readonly ? ", read-only" : "")
    c.saved_em_data && println(io, "  saved K(pi,n)  on, verify ", c.store_verify)
    (c.coset_limit != DEFAULT_COSET_LIMIT || c.cover_limit != DEFAULT_COVER_LIMIT) && println(io, "  covers         at most ", c.coset_limit, " live cosets, ", c.cover_limit, " simplices of a cover")
    c.gc_hint === nothing || println(io, "  gc hint        start Julia with --heap-size-hint=", round(Int, c.gc_hint / MiB), "M")
    for n in c.notes
        println(io, "  note           ", n)
    end
end

# ---- the session default and the configuration of the running computation -----------------------------------------------------------------------------------------
const SESSION_EXEC = Ref{Union{Nothing,ExecutionConfig}}(nothing)
const ACTIVE_EXEC = Base.ScopedValues.ScopedValue{Union{Nothing,ExecutionConfig}}(nothing)
const SCHEDULER_HINT_SHOWN = Ref(false)

"""
    set_default_execution!(cfg::ExecutionConfig)

Use `cfg` for every computation of this session (or job script) that is not given an `exec` keyword. `reset_default_execution!()` goes back to `ExecutionConfig()`.
"""
set_default_execution!(cfg::ExecutionConfig) = (SESSION_EXEC[] = cfg; cfg)
"""
    reset_default_execution!()

Undo [`set_default_execution!`](@ref): later computations use `ExecutionConfig()` again.

**Method.** Clears the session-wide execution setting; no reference.
"""
reset_default_execution!() = (SESSION_EXEC[] = nothing; nothing)

"""
    default_execution() -> ExecutionConfig

The configuration of a call without `exec`: the one of the running computation if there is one, else the session default (`set_default_execution!`), else `ExecutionConfig()`.
"""
function default_execution()
    a = ACTIVE_EXEC[]
    a === nothing || return a
    s = SESSION_EXEC[]
    s === nothing || return s
    return ExecutionConfig()
end

"""
    scheduler_hint(cfg; io = stderr, env = ENV)

If a batch scheduler's job is in the environment and `cfg` is the default configuration, print one line (once per session) that suggests `ExecutionConfig(:cluster)`. It changes nothing else.
"""
function scheduler_hint(cfg::ExecutionConfig; io::IO = stderr, env::AbstractDict = ENV)
    (cfg.source === :default && !SCHEDULER_HINT_SHOWN[]) || return false
    v = scheduler_in_environment(env)
    v === nothing && return false
    SCHEDULER_HINT_SHOWN[] = true
    println(io, "Teocalli: a scheduler job was found ($v); this run uses the default configuration for a personal computer. For the job's allocation use `exec = ExecutionConfig(:cluster)`.")
    return true
end

"The number of worker tasks that `cfg` allows (at most the Julia threads)."
exec_workers(cfg::ExecutionConfig) = min(cfg.workers, Threads.nthreads())

"""
    with_execution(f, cfg::ExecutionConfig)

Run `f()` with `cfg` active in this task and the tasks it spawns: the number of workers of parallel regions, and one thread for BLAS and for FLINT inside the workers.
"""
function with_execution(f, cfg::ExecutionConfig)
    pin_library_threads!()
    return Base.ScopedValues.with(f, ACTIVE_EXEC => cfg)
end

const LIBRARY_THREADS_PINNED = Ref(false)
"BLAS and FLINT use one thread each: the parallelism of Teocalli is over the generators, and a library that also spawns threads would oversubscribe the cores."
function pin_library_threads!()
    LIBRARY_THREADS_PINNED[] && return nothing
    try LinearAlgebra.BLAS.set_num_threads(1) catch end
    try Nemo.flint_set_num_threads(1) catch end
    LIBRARY_THREADS_PINNED[] = true
    return nothing
end

"""
    resource_budget(cfg::ExecutionConfig; started = nothing) -> ResourceBudget

The budget of a run under `cfg`: the resident limit `cfg.memory` (reduced to the cgroup limit by `with_budget`), the heap bounded by the same number, the shedding level of `cfg.memo_shedding`
(`:early`: from half of the memory, `:near_limit`: from 0.85 of it, `:off`: never), the time limit and the deadline.
"""
function resource_budget(cfg::ExecutionConfig)
    bytes = cfg.memory
    soft = cfg.memo_shedding === :early ? bytes ÷ 2 : cfg.memo_shedding === :near_limit ? round(Int, 0.85 * bytes) : bytes
    return ResourceBudget(; seconds = cfg.seconds, bytes, soft, rss = cfg.memory, rss_fraction = cfg.memory_fraction, deadline = cfg.deadline)
end
