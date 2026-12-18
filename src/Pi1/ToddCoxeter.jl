# SPDX-License-Identifier: GPL-3.0-or-later
# Todd-Coxeter coset enumeration of the trivial subgroup (HLT strategy): the regular action of the group of a presentation on its own elements, as a coset table.
# Columns of the working table: generator x is column 2x-1 and its inverse is column 2x. A coset is dead once it is merged into a smaller one (`p[c] != c`); the
# base coset 1 is always the least of its class, so it stays alive.
# Method: HLT coset enumeration; ref: Holt-Eick-O'Brien, Handbook of Computational Group Theory, 5.1-5.3.

"""
    CosetEnumeration

The outcome of `coset_enumeration`. `status` is `:complete` (`order` cosets, `table` an `order × k` matrix: `table[c, x]` is the coset reached from coset `c` by the
`x`-th generator, in the standard order of a breadth-first search from coset 1 by generators and their inverses, `gens[x]` the original id of that generator),
`:over_limit` (more than `limit` live cosets after a lookahead) or `:over_budget` (`seconds` or `max_defined` reached). `relators` are the relators on the
renumbered generators 1..k. `peak` is the most live cosets at one time, `defined` the cosets defined in all, `lookaheads` and `compactions` count the two
recovery steps. For a status other than `:complete`, `order` is 0 and `table` is empty.
"""
struct CosetEnumeration
    status::Symbol
    order::Int
    table::Matrix{Int32}
    gens::Vector{Int}
    relators::Vector{Word}
    limit::Int
    peak::Int
    defined::Int
    lookaheads::Int
    compactions::Int
    seconds::Float64
end

mutable struct ToddCoxeterState
    ncols::Int
    tab::Vector{Int32}
    p::Vector{Int32}
    nalloc::Int
    nlive::Int
    queue::Vector{Int32}
    limit::Int
    maxrows::Int
    peak::Int
    defined::Int
    max_defined::Int
    deadline::Float64
    timeout::Bool
    lookaheads::Int
    compactions::Int
end

@inline tc_inv(j::Int) = isodd(j) ? j + 1 : j - 1
@inline tc_col(g::Integer) = g > 0 ? 2 * Int(g) - 1 : -2 * Int(g)
@inline tc_get(S::ToddCoxeterState, c::Integer, j::Int) = @inbounds S.tab[(Int(c) - 1) * S.ncols + j]
@inline tc_set!(S::ToddCoxeterState, c::Integer, j::Int, v::Integer) = @inbounds S.tab[(Int(c) - 1) * S.ncols + j] = v

function tc_new!(S::ToddCoxeterState)
    c = S.nalloc += 1
    if length(S.p) < c
        cap = max(2 * length(S.p), 64)
        resize!(S.p, cap); resize!(S.tab, cap * S.ncols)
    end
    S.p[c] = c
    for j in 1:S.ncols
        tc_set!(S, c, j, 0)
    end
    S.nlive += 1
    S.nlive > S.peak && (S.peak = S.nlive)
    return c
end

function tc_rep(S::ToddCoxeterState, c::Integer)
    r = Int(c)
    while S.p[r] != r
        r = S.p[r]
    end
    c = Int(c)
    while c != r
        nxt = S.p[c]; S.p[c] = r; c = nxt
    end
    return r
end

function tc_merge!(S::ToddCoxeterState, a::Integer, b::Integer)
    a = tc_rep(S, a); b = tc_rep(S, b)
    a == b && return
    a > b && ((a, b) = (b, a))
    S.p[b] = a; S.nlive -= 1; push!(S.queue, b)
    return
end

# Merge the classes of a and b and every consequence (the table of a dead coset is folded into its representative's).
# Method: coincidence processing; ref: Holt-Eick-O'Brien, Handbook of CGT, 5.1 (COINCIDENCE).
function tc_coincidence!(S::ToddCoxeterState, a::Integer, b::Integer)
    tc_merge!(S, a, b)
    q = 1
    while q <= length(S.queue)
        e = S.queue[q]; q += 1
        for x in 1:S.ncols
            f = tc_get(S, e, x)
            f == 0 && continue
            tc_set!(S, f, tc_inv(x), 0)
            e1 = tc_rep(S, e); f1 = tc_rep(S, f)
            g = tc_get(S, e1, x)
            if g != 0
                tc_merge!(S, f1, g)
            else
                h = tc_get(S, f1, tc_inv(x))
                if h != 0
                    tc_merge!(S, e1, h)
                else
                    tc_set!(S, e1, x, f1); tc_set!(S, f1, tc_inv(x), e1)
                end
            end
        end
    end
    empty!(S.queue)
    return
end

# a new coset after coset `c` by column `x`; 0 if there is no room (live limit or row limit) or the budget is spent
function tc_define!(S::ToddCoxeterState, c::Integer, x::Int)
    (S.nlive >= S.limit || S.nalloc >= S.maxrows) && return 0
    if S.defined >= S.max_defined || ((S.defined & 0xfff) == 0xfff && time() > S.deadline)
        S.timeout = true
        return 0
    end
    n = tc_new!(S)
    S.defined += 1
    tc_set!(S, c, x, n); tc_set!(S, n, tc_inv(x), c)
    return n
end

# Scan the relator `w` (columns) from coset c, forwards and backwards: a gap of one letter is a deduction, a clash a coincidence, a longer gap a new coset when `fill`.
# Method: HLT scan-and-fill; ref: Holt-Eick-O'Brien, Handbook of CGT, 5.1 (SCAN, SCANANDFILL).
function tc_scan!(S::ToddCoxeterState, c::Integer, w::Vector{Int}, fill::Bool)
    f = Int(c); b = Int(c); i = 1; j = length(w)
    while true
        while i <= j
            t = tc_get(S, f, w[i]); t == 0 && break
            f = t; i += 1
        end
        if i > j
            f != b && tc_coincidence!(S, f, b)
            return :ok
        end
        while j >= i
            t = tc_get(S, b, tc_inv(w[j])); t == 0 && break
            b = t; j -= 1
        end
        if j < i
            tc_coincidence!(S, f, b)
            return :ok
        elseif j == i
            tc_set!(S, f, w[i], b); tc_set!(S, b, tc_inv(w[i]), f)
            return :ok
        elseif fill
            tc_define!(S, f, w[i]) == 0 && return :full
        else
            return :ok
        end
    end
end

# Scan every relator at every live coset without defining anything: only deductions and coincidences.
function tc_lookahead!(S::ToddCoxeterState, rels::Vector{Vector{Int}})
    S.lookaheads += 1
    c = 1
    while c <= S.nalloc
        if S.p[c] == c
            for w in rels
                S.p[c] != c && break
                tc_scan!(S, c, w, false)
            end
        end
        c += 1
    end
    return
end

# Renumber the live cosets 1..nlive in order (only between two cosets of the main loop, when the queue is empty); returns the map of old to new numbers.
function tc_compact!(S::ToddCoxeterState)
    S.compactions += 1
    newid = zeros(Int32, S.nalloc); n = 0
    for c in 1:S.nalloc
        S.p[c] == c && (newid[c] = (n += 1))
    end
    for c in 1:S.nalloc
        S.p[c] == c || continue
        nc = Int(newid[c])
        for j in 1:S.ncols
            t = tc_get(S, c, j)
            t == 0 || newid[t] != 0 || error("coset table: a live coset points to a dead one")
            tc_set!(S, nc, j, t == 0 ? 0 : newid[t])
        end
    end
    for c in 1:n
        S.p[c] = c
    end
    S.nalloc = n
    return newid
end

# the standard form of a complete table: cosets numbered by a breadth-first search from coset 1, columns 1, 1', 2, 2', ...
function tc_standard_table(S::ToddCoxeterState)
    k = S.ncols ÷ 2
    newid = zeros(Int, S.nalloc); newid[1] = 1
    order = Int[1]; head = 1
    while head <= length(order)
        c = order[head]; head += 1
        for j in 1:S.ncols
            t = tc_get(S, c, j)
            t == 0 && error("coset table: the enumeration ended with an undefined entry")
            if newid[t] == 0
                newid[t] = length(order) + 1; push!(order, t)
            end
        end
    end
    length(order) == S.nlive || error("coset table: the live cosets are not all reached from coset 1")
    table = Matrix{Int32}(undef, length(order), k)
    for (r, c) in enumerate(order), x in 1:k
        table[r, x] = newid[tc_get(S, c, 2x - 1)]
    end
    return table
end

"""
    coset_enumeration(relators, ngens; limit = 2^20, seconds = Inf, max_defined = typemax(Int)) -> CosetEnumeration
    coset_enumeration(P::Presentation; kw...)

The cosets of the trivial subgroup of the group with the given relators (words of signed generator ids on 1..ngens), that is, the group's elements with the
action of each generator by right multiplication; for a `Presentation` the alive generators are renumbered 1..k and `gens` records the original ids.
HLT strategy with coincidence processing. When `limit` live cosets exist and a new one is wanted, a lookahead (scanning without defining) runs; if more than
0.9 `limit` live cosets remain, the result is `:over_limit`. Dead cosets are removed by renumbering when the table has `1.5 limit` rows. `seconds` (polled
every 4096 definitions) and `max_defined` stop the run as `:over_budget`. A complete table is standardized (breadth-first numbering), so the result for a
presentation is canonical; the group is infinite or large exactly when the status is not `:complete`.

**Method.** HLT coset enumeration.

**Reference.** Holt-Eick-O'Brien, Handbook of Computational Group Theory, 5.1-5.3 (Todd-Coxeter with scan-and-fill, lookahead, coincidences).
"""
function coset_enumeration(relators::AbstractVector, ngens::Integer; limit::Integer = 2^20, seconds::Real = Inf, max_defined::Integer = typemax(Int),
                           gens::AbstractVector{<:Integer} = collect(1:ngens))
    t0 = time()
    limit >= 1 || throw(ArgumentError("coset_enumeration: limit = $limit should be at least 1"))
    k = Int(ngens)
    rels = Vector{Int}[Int[tc_col(g) for g in r] for r in relators if !isempty(r)]
    for r in relators, g in r
        (g != 0 && abs(g) <= k) || throw(ArgumentError("coset_enumeration: generator $g out of range 1..$k"))
    end
    S = ToddCoxeterState(2k, Int32[], Int32[], 0, 0, Int32[], Int(limit), Int(limit) + Int(limit) ÷ 2 + 1, 0, 0, Int(max_defined), t0 + Float64(seconds), false, 0, 0)
    tc_new!(S)
    result(status) = CosetEnumeration(status, status === :complete ? S.nlive : 0, status === :complete ? tc_standard_table(S) : Matrix{Int32}(undef, 0, k), collect(Int, gens),
                                      Word[Int32.(r) for r in relators if !isempty(r)], Int(limit), S.peak, S.defined, S.lookaheads, S.compactions, time() - t0)
    c = 1
    while c <= S.nalloc
        if S.p[c] != c
            c += 1; continue
        end
        full = false
        for w in rels
            S.p[c] != c && break
            tc_scan!(S, c, w, true) === :full && (full = true; break)
        end
        if !full && S.p[c] == c
            for x in 1:S.ncols
                tc_get(S, c, x) == 0 || continue
                tc_define!(S, c, x) == 0 && (full = true; break)
            end
        end
        if full
            S.timeout && return result(:over_budget)
            if S.nlive < S.limit && S.nalloc > S.nlive
                S.p[c] == c && (c = Int(tc_compact!(S)[c]))      # room after removing the dead rows
            else
                tc_lookahead!(S, rels)
                S.timeout && return result(:over_budget)
                S.nlive > 0.9 * S.limit && return result(:over_limit)
                S.nalloc > S.nlive && S.p[c] == c && (c = Int(tc_compact!(S)[c]))
            end
            continue                                                  # the same coset again (or the next one if it died)
        end
        c += 1
    end
    return result(:complete)
end

function coset_enumeration(P::Presentation; kw...)
    gens = [x for x in 1:P.ngens if P.alive[x]]
    col = zeros(Int, P.ngens)
    for (i, x) in enumerate(gens)
        col[x] = i
    end
    rels = [Int32[g > 0 ? col[g] : -col[-g] for g in r] for r in P.relators]
    any(r -> any(==(0), r), rels) && throw(TietzeError("a relator of the presentation uses a dead generator"))
    return coset_enumeration(rels, length(gens); gens, kw...)
end

function Base.show(io::IO, ::MIME"text/plain", e::CosetEnumeration)
    print(io, "coset enumeration: ", e.status === :complete ? "complete, $(e.order) cosets" : String(e.status), " (", length(e.gens), " generators, ", length(e.relators), " relators; peak ", e.peak,
          " live, ", e.defined, " defined, ", e.lookaheads, " lookaheads, ", e.compactions, " compactions)")
end
Base.show(io::IO, e::CosetEnumeration) = print(io, "CosetEnumeration(:", e.status, ", ", e.order, ")")
