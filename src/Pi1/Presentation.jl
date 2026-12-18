# SPDX-License-Identifier: GPL-3.0-or-later
# Words and presentations on generators 1..n; a word is a Vector{Int32} of signed generator ids (-x is the inverse of x).

const Word = Vector{Int32}

"""
    inverse(w)

The inverse word. # Method: free group inversion; ref: Lyndon-Schupp I.1.
"""
inverse(w::AbstractVector{<:Integer}) = Int32[-x for x in Iterators.reverse(w)]

"""
    freely_reduce(w) -> Word

Cancel adjacent x x^-1. # Method: stack reduction; ref: Lyndon-Schupp I.1.
"""
function freely_reduce(w::AbstractVector{<:Integer})
    out = Word()
    for x in w
        if !isempty(out) && out[end] == -x
            pop!(out)
        else
            push!(out, x)
        end
    end
    return out
end

"""
    cyclically_reduce(w) -> Word

Free reduction, then cancel first/last pairs. # Method: cyclic reduction; ref: Lyndon-Schupp I.1.
"""
function cyclically_reduce(w::AbstractVector{<:Integer})
    r = freely_reduce(w)
    lo, hi = 1, length(r)
    while lo < hi && r[lo] == -r[hi]
        lo += 1; hi -= 1
    end
    return r[lo:hi]
end

# above this length relators are not rotated to a canonical form (the quadratic cost is not worth the dedup)
const CANON_MAX = 200

"""
    canonical(w) -> Word

The lexicographically least rotation of `w` and of its inverse; equal relators up to rotation and inversion have equal
canonical forms. Words longer than $CANON_MAX are returned as they are. # Method: least rotation by comparison.
"""
function canonical(w::Word)
    n = length(w)
    (n <= 1 || n > CANON_MAX) && return n == 1 && w[1] < 0 ? Int32[-w[1]] : w
    best = w
    for v in (w, inverse(w)), s in 0:n - 1
        cand = vcat(v[s + 1:end], v[1:s])
        cand < best && (best = cand)
    end
    return best
end

"""
    Presentation(ngens, relators)

A group presentation on generators 1..ngens. Relators are cyclically reduced; empty ones and duplicates (up to rotation and
inversion) are dropped, keeping the first. `alive[x]` is false once generator x has been eliminated by a Tietze move.

**Method.** Finite presentation.

**Reference.** Lyndon-Schupp II.1.
"""
mutable struct Presentation
    ngens::Int
    alive::BitVector
    relators::Vector{Word}
    seen::Set{Word}          # canonical forms of the relators
end

function Presentation(ngens::Integer, relators)
    P = Presentation(ngens, trues(ngens), Word[], Set{Word}())
    for r in relators
        any(x -> x == 0 || abs(x) > ngens, r) && throw(ArgumentError("generator out of range in relator"))
        c = cyclically_reduce(r)
        isempty(c) && continue
        k = canonical(c)
        k in P.seen && continue
        push!(P.seen, k); push!(P.relators, c)
    end
    return P
end

Base.copy(P::Presentation) = Presentation(P.ngens, copy(P.alive), [copy(r) for r in P.relators], copy(P.seen))

nalive(P::Presentation) = count(P.alive)
total_length(P::Presentation) = sum(length, P.relators; init = 0)

"Counts of the presentation: alive generators, relators, total relator length."
size_summary(P::Presentation) = (gens = nalive(P), relators = length(P.relators), length = total_length(P))

"""
    TietzeError

A Tietze move that does not apply (replay of a bad move list).
"""
struct TietzeError <: Exception
    msg::String
end
Base.showerror(io::IO, e::TietzeError) = print(io, "TietzeError: ", e.msg)

"""
    DeadlineExceeded(where)

Thrown by the long steps of the gate (`edge_path_presentations`, `simplify!`, `simplified_component`, `pi1_gate`) when `time()` passes the `deadline` they were given
(the gate on a universal cover of ``10^{5}`` simplices and more has no budget of its own). The caller reports it as a stop, never as a result.
"""
struct DeadlineExceeded <: Exception
    where::String
end
Base.showerror(io::IO, e::DeadlineExceeded) = print(io, "DeadlineExceeded: the time limit passed in ", e.where)

"""
    eliminate!(P, x, i) -> Word

Tietze elimination of generator `x` using relator number `i`, in which `x` occurs exactly once: write the relator as
``x^{e}`` v up to rotation, so x = w with w = v^-1 (e = 1) or w = v (e = -1), a word in the other generators; substitute `w` for x in every other relator, drop
relator `i`, reduce, drop empty and duplicate relators. Returns `w`. Throws `TietzeError` if `x` is dead or does not occur
exactly once in relator `i`. Deterministic: the move list of `simplify!` replays through this function.

**Method.** Tietze elimination of a generator that occurs once in a relator.

**Reference.** Lyndon-Schupp II.2.
"""
function eliminate!(P::Presentation, x::Integer, i::Integer)
    (1 <= x <= P.ngens && P.alive[x]) || throw(TietzeError("generator $x is not alive"))
    (1 <= i <= length(P.relators)) || throw(TietzeError("no relator number $i"))
    r = P.relators[i]
    pos = findall(g -> abs(g) == x, r)
    length(pos) == 1 || throw(TietzeError("generator $x occurs $(length(pos)) times in relator $i, not once"))
    k = pos[1]
    e = sign(r[k])
    v = vcat(r[k + 1:end], r[1:k - 1])       # r ~ x^e v, so x^e = v^-1
    w = freely_reduce(e > 0 ? inverse(v) : v)
    delete!(P.seen, canonical(r))
    deleteat!(P.relators, i)
    P.alive[x] = false
    out = Word[]
    for r2 in P.relators
        if any(g -> abs(g) == x, r2)
            delete!(P.seen, canonical(r2))
            s = Word()
            for g in r2
                abs(g) == x ? append!(s, g > 0 ? w : inverse(w)) : push!(s, g)
            end
            c = cyclically_reduce(s)
            isempty(c) && continue
            key = canonical(c)
            key in P.seen && continue
            push!(P.seen, key); push!(out, c)
        else
            push!(out, r2)
        end
    end
    P.relators = out
    return w
end

# The best (relator, generator) pair for the next elimination: least growth of the total length, then shortest relator,
# then least generator id. Growth of substituting x by a word of length L-1 in the cnt[x]-1 other occurrences, minus L.
function best_elimination(P::Presentation, scratch::Vector{Int32})
    cnt = zeros(Int, P.ngens)
    for r in P.relators, g in r
        cnt[abs(g)] += 1
    end
    best = nothing; bestkey = (typemax(Int), typemax(Int), typemax(Int), typemax(Int))
    for (i, r) in enumerate(P.relators)
        for g in r
            scratch[abs(g)] += 1
        end
        L = length(r)
        for g in r
            x = abs(g)
            if scratch[x] == 1
                key = ((cnt[x] - 1) * (L - 2) - L, L, x, i)
                key < bestkey && (bestkey = key; best = (x, i, key[1]))
            end
        end
        for g in r
            scratch[abs(g)] = 0
        end
    end
    return best
end

"""
    simplify!(P; max_length = nothing, deadline = Inf) -> (moves, stack)

Greedy Tietze elimination until no relator has a generator occurring once, or the total length would pass `max_length`
(default 20 × the initial length + 10_000). A `time()` past `deadline` (seconds since the epoch, checked before each elimination) throws `DeadlineExceeded`. `moves` is the list of `(x, i)` pairs for replay through `eliminate!`; `stack` is the
list of `(x, w)` (x = w at the time of elimination) in order, for lifting maps to the eliminated generators.

**Method.** Tietze elimination, GAP TzEliminate style.

**Reference.** Havas 1974 and the GAP manual, chapter Presentations.
"""
function simplify!(P::Presentation; max_length::Union{Nothing,Int} = nothing, deadline::Float64 = Inf)
    cap = something(max_length, 20 * total_length(P) + 10_000)
    scratch = zeros(Int32, P.ngens)
    moves = Tuple{Int,Int}[]
    stack = Tuple{Int,Word}[]
    while true
        time() > deadline && throw(DeadlineExceeded("Tietze simplification"))
        c = best_elimination(P, scratch)
        c === nothing && break
        x, i, delta = c
        total_length(P) + delta > cap && break
        w = eliminate!(P, x, i)
        push!(moves, (x, i)); push!(stack, (x, w))
    end
    return moves, stack
end

"""
    replay_moves(P0, moves) -> Presentation

Apply the move list to a copy of `P0`. Throws `TietzeError` on the first move that does not apply.

**Method.** Replay of Tietze moves.

**Reference.** Lyndon-Schupp II.2.
"""
function replay_moves(P0::Presentation, moves)
    P = copy(P0)
    for (x, i) in moves
        eliminate!(P, x, i)
    end
    return P
end

"""
    abelianization(P) -> AbelianGroup

Z^(alive generators) modulo the exponent-sum rows of the relators (exponent sums by checked addition).

**Method.** Abelianization of a presentation, Smith form.

**Reference.** Lyndon-Schupp II.1 and Cohen 2.4.
"""
function abelianization(P::Presentation)
    col = zeros(Int, P.ngens)
    n = 0
    for x in 1:P.ngens
        P.alive[x] && (col[x] = (n += 1))
    end
    M = zeros(Int, length(P.relators), n)
    for (i, r) in enumerate(P.relators), g in r
        c = col[abs(g)]
        c == 0 && throw(TietzeError("relator $i uses dead generator $(abs(g))"))
        M[i, c] = Base.checked_add(M[i, c], g > 0 ? 1 : -1)
    end
    return abelian_group_from_relations(M, n)
end
