# SPDX-License-Identifier: GPL-3.0-or-later
# Morphisms of graded modules (source, target, degree, rule, strategy, origin), with memoisation of generator images.
#   strategy = :generator: `rule(n, id)` is the image of generator `id` of degree `n` (a Combination of degree n + degree); the result is stored.
#   strategy = :combination: `rule(c)` is the image of a combination; nothing is stored.
# The memo is a vector per degree indexed by source id, for every degree; there is no clock and no eviction by run time
# (memory pressure is handled by `shed_memos!`, Interning.jl); no global registry by `origin`. `rule` is typed `Function`, not by its
# closure type (see ChainComplexes.jl: compile time of composites).

"""
    Morphism{S,T}

A morphism of degree `degree` from the graded module of `source` to that of `target` (complexes). `maxdeg` is the largest source
degree at which it can be applied: `min(source.maxdeg, target.maxdeg - degree)`. `origin` is a tuple whose first element names the
construction (`:zero_morphism`, `:identity_morphism`, `:compose`, ...), kept for printing, provenance and the shortcuts of `compose`/`morphism_add`.
"""
struct Morphism{S,T}
    source::S
    target::T
    degree::Int
    rule::Function
    strategy::Symbol
    maxdeg::Int
    name::String
    origin::Tuple
    memo::MemoTable
end

"""
    build_morphism(source, target, degree, rule; strategy = :generator, name = "", origin = (:build_morphism, name), memo = MemoTable()) -> Morphism

The morphism of degree `degree` from `source` to `target` with the rule `rule` (see the header for the two strategies). Its `maxdeg` is
`min(source.maxdeg, target.maxdeg - degree)`.
"""
function build_morphism(source, target, degree::Integer, rule; strategy::Symbol = :generator, name::AbstractString = "",
                    origin::Tuple = (:build_morphism, String(name)), memo::MemoTable = MemoTable(name))
    strategy in (:generator, :combination) || throw(ArgumentError("strt must be :gnrt or :cmbn, got $strategy"))
    maxdeg = min(source.maxdeg, target.maxdeg - Int(degree))
    return Morphism(source, target, Int(degree), rule, strategy, maxdeg, String(name), origin, memo)
end

# ---- the census of evaluations (profiling only: nothing is recorded unless `WATCH_ENABLED[]`) ---------------------------------------------------------------
# For every map (by name) and source degree: the evaluations, the distinct generators they were made on (a bit set), how many results were zero and how many of those
# were into a degree where the target has no generator, and, by the term k of the perturbation series (-h delta)^k that was running (`CUR_TERM`, `CUR_SIGMA`), the
# first-time evaluations and the zero results among them.
mutable struct EvalStat
    seen::BitSet
    evals::Int
    zeros::Int
    zero_degree::Int
    terms::Int
    byterm::Dict{Tuple{Int,Int},Vector{Int}}      # (sigma id, term k) => [first-time evaluations, zero results among them]
end
EvalStat() = EvalStat(BitSet(), 0, 0, 0, 0, Dict{Tuple{Int,Int},Vector{Int}}())
const EVAL_STATS = Dict{Tuple{String,Int},EvalStat}()
const CUR_TERM = Ref(-1)
const CUR_SIGMA = Ref(0)

function record_eval!(m::Morphism, n::Int, id::Integer, c::Combination)
    st = get!(EvalStat, EVAL_STATS, (first(m.name, 60), n))
    st.evals += 1
    first_time = !(Int(id) in st.seen)
    first_time && push!(st.seen, Int(id))
    z = isempty(c.ids)
    if z
        st.zeros += 1
        tg = m.target.graded_module
        (c.degree < tg.mindeg || c.degree > tg.maxdeg || (is_effective(tg) && generator_count(tg, c.degree) == 0)) && (st.zero_degree += 1)
    else
        st.terms += length(c.ids)
    end
    if first_time
        e = get!(() -> zeros(Int, 2), st.byterm, (CUR_SIGMA[], CUR_TERM[]))
        e[1] += 1; z && (e[2] += 1)
    end
    return nothing
end

"""
    apply_to_generator(m, n, id) -> Combination

The image of generator `id` of degree `n`. A `:generator` morphism computes it once.
"""
function apply_to_generator(m::Morphism, n::Integer, id::Integer)
    @check_degree("morphism $(m.name)", n, m.maxdeg)
    m.strategy === :combination && return m.rule(term_combination(n, id))
    r = memo_get(m.memo, Int(n), id)
    r === nothing || return r
    check_budget("a morphism evaluation")          # one check per evaluation that is not a memo hit (a single column of a differential made of such evaluations can use tens of GiB between two checks)
    c = m.rule(Int(n), Int32(id))::Combination
    c.degree == n + m.degree || error("morphism $(m.name): image of degree $(c.degree), expected $(n + m.degree)")
    WATCH_ENABLED[] && record_eval!(m, Int(n), id, c)
    return memo_put!(m.memo, Int(n), id, c)
end

"""
    apply(m, c) -> Combination

The image of a combination.
"""
function apply(m::Morphism, c::Combination)
    iszero(c) && return zero_combination(c.degree + m.degree)
    @check_degree("morphism $(m.name)", c.degree, m.maxdeg)
    r = if m.strategy === :combination
        m.rule(c)::Combination
    else
        lincomb(c.degree + m.degree, Combination[apply_to_generator(m, c.degree, i) for i in c.ids], c.coefficients)
    end
    r.degree == c.degree + m.degree || error("morphism $(m.name): image of degree $(r.degree), expected $(c.degree + m.degree)")
    return r
end
(m::Morphism)(c::Combination) = apply(m, c)

"Forget the stored images of `m`."
clear_memo!(m::Morphism) = (clear_memo!(m.memo); m)

"""
    differential(C) -> Morphism

The differential of `C` as a `:generator` morphism of degree -1 (sharing the memo of `C`).
"""
differential(C::ChainComplex) = build_morphism(C, C, -1, (n, id) -> diff_compute(C, n, id); strategy = :generator, name = "d($(C.name))",
                                   origin = (:differential, C.name), memo = C.memo)
