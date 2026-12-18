# SPDX-License-Identifier: GPL-3.0-or-later
# Interning of generators and memo tables. Each (graded module, degree) interns its generators to Int32 ids, and the memo
# tables of morphisms are vectors indexed by id, so that a lookup is an array access, not a search.

"""
    Interner{G}

Generators of one degree of one graded module, numbered 1, 2, ... in order of interning. A `closed` interner (an effective
module: the basis is known) refuses a generator outside the basis; an open one (locally effective) numbers by first appearance.

Safe for the worker tasks of a parallel region (src/Algebra/Parallel.jl): the table from generator to id is split in `nshard` dictionaries by hash, each with its own spin lock;
a new generator takes the next id under `idlock`; the generators are in `store`, a vector that is never resized in place (it is replaced by a larger copy, published atomically before the
new `count`), so that `generator` reads without any lock. A closed interner is read-only and is read without a lock. Outside a parallel region nothing is locked.
"""
mutable struct Interner{G}
    @atomic store::Vector{G}        # slots 1..count are set
    @atomic count::Int
    shards::Vector{Dict{G,Int32}}
    slocks::Vector{Threads.SpinLock}
    idlock::Threads.SpinLock
    closed::Bool
    owner::String          # the name of the graded module (for the profiler's census only)
end
function Interner{G}(; closed::Bool = false, owner::AbstractString = "", nshard::Integer = 16) where {G}
    I = Interner{G}(Vector{G}(undef, 8), 0, [Dict{G,Int32}() for _ in 1:nshard], [Threads.SpinLock() for _ in 1:nshard], Threads.SpinLock(), closed, String(owner))
    WATCH_ENABLED[] && push!(WATCHED_INTERNERS, WeakRef(I))
    return I
end

Base.length(I::Interner) = @atomic :acquire I.count

"The id of generator `g`, interning it if the interner is open. Throws `ArgumentError` for a foreign generator of a closed one."
function intern!(I::Interner{G}, g::G) where {G}
    k = length(I.shards)
    s = k == 1 ? 1 : Int(hash(g) % UInt(k)) + 1
    d = @inbounds I.shards[s]                 # s in 1:k (k = length of shards, slocks)
    if I.closed || !PARALLEL[]
        id = get(d, g, Int32(0))
        id != 0 && return id
        I.closed && throw(ArgumentError("generator $g is not in the basis of this degree"))
        return intern_new!(I, d, g)
    end
    l = @inbounds I.slocks[s]
    lock(l)
    try
        id = get(d, g, Int32(0))
        id != 0 && return id
        return intern_new!(I, d, g)
    finally
        unlock(l)
    end
end

function intern_new!(I::Interner{G}, d::Dict{G,Int32}, g::G) where {G}
    par = PARALLEL[]
    par && lock(I.idlock)
    try
        n = (@atomic :monotonic I.count) + 1
        n > typemax(Int32) && throw(OverflowError("more than 2^31 - 1 generators in one degree"))
        n & 16383 == 0 && check_budget("interning generators")        # a loop that interns millions of new generators has no other check point
        st = @atomic :monotonic I.store
        if n > length(st)
            bigger = Vector{G}(undef, 2 * length(st))
            copyto!(bigger, 1, st, 1, n - 1)
            @atomic :release I.store = bigger          # published before the count that needs it
            st = bigger
        end
        @inbounds st[n] = g                    # n <= length(st): grown above
        @atomic :release I.count = n
        d[g] = Int32(n)
        return Int32(n)
    finally
        par && unlock(I.idlock)
    end
end

"The generators of the interner, in the order of their ids (a copy)."
generators(I::Interner) = (n = length(I); st = @atomic :acquire I.store; st[1:n])

"The generator with id `id`."
@inline function generator(I::Interner, id::Integer)
    n = @atomic :acquire I.count
    (1 <= id <= n) || throw(BoundsError(I, id))
    st = @atomic :acquire I.store
    return @inbounds st[id]                    # 1 <= id <= count <= length(st), checked above
end

"""
    MemoTable

Results of a `:generator` morphism, per degree, indexed by source id (an unassigned slot = not computed yet), with hit and miss counters. A result is stored as a `Combination` without spare capacity;
under memory pressure `compact_memos!` repacks the short results (fewer than `PACK_BELOW` terms) of the tables that have been hit least, each in one `Memory{Int}`, `[degree, id_1, coefficient_1, id_2, coefficient_2, ...]` (a combination is three heap objects of its own plus
a header per vector, about 170 bytes for one term; packed it is one object of 48, and the collector marks one object instead of five), and `memo_get` unpacks it into
a new `Combination` that replaces it in the table at its first hit (results nothing asks for twice stay packed; a result that is asked for is worth its full size, and every later hit
returns the stored object without copying). A computed zero is the shared zero of its degree.
There is no clock and no per-degree bound; under memory pressure `shed_memos!` empties whole tables, chosen by use, never by run time.
"""
mutable struct MemoTable
    tables::Dict{Int,Vector{Union{Nothing,Combination,Memory{Int}}}}
    hits::Int
    misses::Int
    owner::String          # the name of the morphism or complex (for the profiler's census)
    entries::Int           # stored results and the estimated bytes they take, for `shed_memos!`
    bytes::Int
    hits_all::Int          # hits since the table was made (`hits` restarts at every shedding)
    skipped::Int           # results not stored because the table had not paid back (see `memo_put!`)
    lock::Threads.SpinLock # taken while a parallel region runs; held for a few loads and stores only (`shed_memos!` and `compact_memos!` hold it longer)
end
# every table is known to `shed_memos!` through a weak reference; the dead ones are dropped when the registry has doubled since the last purge
const MEMO_REGISTRY = WeakRef[]

# The live tables of the registry. Each weak reference is read once: the collector may free a table at any allocation, so a reference that was alive when the registry was
# filtered can be `nothing` when it is read again (the property test of the memo tables, test/properties.jl, checks this).
function live_memo_tables()
    filter!(w -> w.value !== nothing, MEMO_REGISTRY)
    tabs = MemoTable[]
    for w in MEMO_REGISTRY
        m = w.value
        m === nothing || push!(tabs, m)
    end
    return tabs
end
const MEMO_PURGE_AT = Ref(1024)
function MemoTable(owner::AbstractString = "")
    m = MemoTable(Dict{Int,Vector{Union{Nothing,Combination,Memory{Int}}}}(), 0, 0, String(owner), 0, 0, 0, 0, Threads.SpinLock())
    shared() do
        if length(MEMO_REGISTRY) >= MEMO_PURGE_AT[]
            filter!(w -> w.value !== nothing, MEMO_REGISTRY)
            MEMO_PURGE_AT[] = max(1024, 2 * length(MEMO_REGISTRY))
        end
        push!(MEMO_REGISTRY, WeakRef(m))
        WATCH_ENABLED[] && push!(WATCHED_MEMOS, WeakRef(m))
    end
    return m
end

const PACK_BELOW = 16          # results with fewer terms are stored packed

# @inbounds: d has 1 + 2n slots for the n terms (ids and coefficients have the same length, the constructor of Combination checks it)
function pack_combination(c::Combination)
    n = length(c.ids)
    d = Memory{Int}(undef, 1 + 2n)
    @inbounds d[1] = c.degree
    @inbounds for i in 1:n
        d[2i] = c.ids[i]; d[2i + 1] = c.coefficients[i]
    end
    return d
end

# @inbounds: 2n + 1 <= length(d) for n = (length(d) - 1) >> 1
function unpack_combination(d::Memory{Int})
    n = (length(d) - 1) >> 1
    ids = Vector{Int32}(undef, n); coefficients = Vector{Int}(undef, n)
    @inbounds for i in 1:n
        ids[i] = d[2i] % Int32; coefficients[i] = d[2i + 1]
    end
    return Combination(@inbounds(d[1]), ids, coefficients)
end

# estimated bytes of a stored result: the packed memory with its header, rounded to the allocator's 16 bytes, or the combination; shared zeros cost only their slot
stored_bytes(d::Memory{Int}) = (24 + 8 * length(d) + 15) & ~15
stored_bytes(c::Combination) = combination_bytes(c)

"The stored result for (degree `n`, id) or `nothing`; counts a hit or a miss."
function memo_get(m::MemoTable, n::Int, id::Integer)
    PARALLEL[] && return lock(() -> memo_get_unlocked(m, n, id), m.lock)
    return memo_get_unlocked(m, n, id)
end
function memo_get_unlocked(m::MemoTable, n::Int, id::Integer)
    id >= 1 || throw(BoundsError(m, id))          # ids are >= 1; with id <= length(v) below, every @inbounds access of this function is in range
    v = get(m.tables, n, nothing)
    x = (v === nothing || id > length(v)) ? nothing : @inbounds v[id]
    if x === nothing
        m.misses += 1
        return nothing
    end
    m.hits += 1; m.hits_all += 1
    x isa Combination && return x
    c = unpack_combination(x)::Combination                  # the first hit promotes a packed result to a combination, so that every later hit returns the stored object
    m.bytes += combination_bytes(c) - stored_bytes(x)
    @inbounds v[id] = c
    return c
end

# A table that holds `MEMO_PROVE` results and has been hit fewer than once per `MEMO_PAYBACK` of them has not paid back: it stops storing (a memo is only a cache).
# (In large towers some tables hold tens of millions of results that are never asked for again.)
const MEMO_PROVE = Ref(1 << 20)
const MEMO_PAYBACK = Ref(32)

function memo_put!(m::MemoTable, n::Int, id::Integer, c::Combination)
    PARALLEL[] && return lock(() -> memo_put_unlocked!(m, n, id, c), m.lock)
    return memo_put_unlocked!(m, n, id, c)
end
function memo_put_unlocked!(m::MemoTable, n::Int, id::Integer, c::Combination; force::Bool = false)
    id >= 1 || throw(BoundsError(m, id))          # ids are >= 1; v is resized to id below, so every @inbounds access of this function is in range
    c = isempty(c.ids) ? zero_combination(c.degree) : c                  # a computed zero is the shared zero combination
    if !force && m.entries >= MEMO_PROVE[] && m.hits_all * MEMO_PAYBACK[] < m.entries
        m.skipped += 1
        return c
    end
    d = isempty(c.ids) ? c : (m.hits == 0 && length(c.ids) < PACK_BELOW) ? pack_combination(c) : tight(c)     # a table that has never been hit stores short results packed
    v = get!(() -> Union{Nothing,Combination,Memory{Int}}[], m.tables, n)
    if id > length(v)
        m.bytes += 8 * (id - length(v))
        old = length(v)
        resize!(v, id)
        @inbounds for i in old + 1:id
            v[i] = nothing
        end
    end
    old = @inbounds v[id]
    if old === nothing
        m.entries += 1
    else
        m.bytes -= stored_bytes(old)
    end
    m.bytes += stored_bytes(d)
    @inbounds v[id] = d
    return c
end

"""
    memo_restore!(m, n, id, c) -> Bool

Store the result `c` of (degree `n`, source `id`) when the table has none (saved data: the payback test of `memo_put!` does not apply, the results were paid for
by an earlier run); `true` if it was added. Counts neither a hit nor a miss.
"""
function memo_restore!(m::MemoTable, n::Int, id::Integer, c::Combination)
    f = () -> begin
        v = get(m.tables, n, nothing)
        (v !== nothing && 1 <= id <= length(v) && @inbounds(v[id]) !== nothing) && return false
        memo_put_unlocked!(m, n, id, c; force = true)
        return true
    end
    return PARALLEL[] ? lock(f, m.lock) : f()
end

"""
    memo_each(f, m)

Call `f(n, id, c)` on every stored result of the table, as a `Combination` (a packed result is unpacked without being promoted in the table), in no particular order.
"""
function memo_each(f, m::MemoTable)
    for (n, v) in m.tables
        for id in eachindex(v)
            x = @inbounds v[id]
            x === nothing && continue
            f(n, id, x isa Combination ? x : unpack_combination(x))
        end
    end
    return nothing
end

"Number of stored results."
memo_size(m::MemoTable) = sum((count(!isnothing, v) for v in values(m.tables)); init = 0)

const MEMO_SHED_MIN = Ref(4 * 2^20)          # tables smaller than this (estimated bytes) are not shed; the tests set it to 0

"""
    compact_memos!(nbytes) -> Int

Repack the short results of the memo tables that have been hit least (fewest hits per stored entry since the last shedding first; tables under `MEMO_SHED_MIN` are
left alone) until about `nbytes` of the estimate are released; returns the estimate released. A repacked result is turned back into a `Combination` by its first hit
(`memo_get`), at the cost of one copy; the values do not change.
"""
function compact_memos!(nbytes::Integer)
    cand = MemoTable[m for m in live_memo_tables() if m.bytes > 0 && m.bytes >= MEMO_SHED_MIN[]]
    sort!(cand; by = m -> (m.hits / max(m.entries, 1), -m.bytes))
    freed = 0
    for m in cand
        freed >= nbytes && break
        lock(m.lock) do
            for v in values(m.tables)
                @inbounds for i in eachindex(v)
                    x = v[i]
                    (x isa Combination && 0 < length(x.ids) < PACK_BELOW) || continue
                    d = pack_combination(x)
                    freed += combination_bytes(x) - stored_bytes(d); m.bytes += stored_bytes(d) - combination_bytes(x)
                    v[i] = d
                end
            end
        end
    end
    return freed
end

"""
    shed_memos!(nbytes) -> Int

Empty memo tables until about `nbytes` of their estimated size are released, those with the fewest hits per stored entry since the last shedding first (a table that
has not been hit stores results that nothing asked for twice); tables under 4 MiB are left alone. The counters of every table restart, so that the next shedding judges
the tables by what they have done since. Returns the estimate released. The order is by use, never by clock; results do not depend on it (a memo is a cache).
"""
function shed_memos!(nbytes::Integer)
    tabs = live_memo_tables()
    cand = [m for m in tabs if m.bytes > 0 && m.bytes >= MEMO_SHED_MIN[]]
    sort!(cand; by = m -> (m.hits / max(m.entries, 1), -m.bytes))
    freed = 0
    for m in cand
        freed >= nbytes && break
        lock(m.lock) do
            freed += m.bytes
            empty!(m.tables); m.entries = 0; m.bytes = 0
        end
    end
    for m in tabs
        m.hits = 0; m.misses = 0
    end
    return freed
end

"Forget every stored result and reset the counters."
function clear_memo!(m::MemoTable)
    empty!(m.tables); m.hits = 0; m.misses = 0; m.entries = 0; m.bytes = 0; m.hits_all = 0
    return m
end
