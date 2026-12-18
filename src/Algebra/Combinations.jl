# SPDX-License-Identifier: GPL-3.0-or-later
# Combinations: finite integer combinations of generators of one degree, as sorted vectors of (id, coefficient) with
# non-zero coefficients. The generators are interned to Int32 ids (see Interning.jl) and the ids are ascending; for an
# effective graded module id order is the order of the generators.
# Coefficients are checked Ints: overflow is an OverflowError, never a wraparound. Combination values are never mutated after
# construction, so results may share vectors with their inputs.

import Base.Checked: checked_add, checked_sub, checked_mul, checked_neg

"""
    Combination(degree, ids, coefficients)

A combination of degree `degree`: `ids` strictly ascending `Int32` generator ids, `coefficients` the matching non-zero `Int` coefficients.
`check_combination` verifies the invariants; the constructors of this file establish them. The constructor itself checks that `ids` and `coefficients` have the same length, the invariant the
`@inbounds` loops of this file rely on (an `ArgumentError` otherwise).
"""
struct Combination
    degree::Int
    ids::Vector{Int32}
    coefficients::Vector{Int}
    function Combination(degree::Int, ids::Vector{Int32}, coefficients::Vector{Int})
        length(ids) == length(coefficients) || throw(ArgumentError("Cmbn: $(length(ids)) ids and $(length(coefficients)) coefficients"))
        return new(degree, ids, coefficients)
    end
end
Combination(degree::Integer, ids::AbstractVector, coefficients::AbstractVector) = Combination(Int(degree), convert(Vector{Int32}, ids), convert(Vector{Int}, coefficients))

Base.length(c::Combination) = length(c.ids)
Base.iszero(c::Combination) = isempty(c.ids)
Base.:(==)(a::Combination, b::Combination) = a.degree == b.degree && a.ids == b.ids && a.coefficients == b.coefficients
Base.hash(c::Combination, h::UInt) = hash(c.coefficients, hash(c.ids, hash(c.degree, hash(:Combination, h))))
Base.show(io::IO, c::Combination) = print(io, "Cmbn(", c.degree, ", ", join(("$(k)*g$(i)" for (i, k) in terms(c)), " + "), ")")

"The terms of `c` as (id, coefficient) pairs, ascending in id."
terms(c::Combination) = zip(c.ids, c.coefficients)

"""
    zero_combination(degree) -> Combination

The zero combination of degree `degree`.
"""
function zero_combination(degree::Integer)
    ZERO_COMBINATION_MIN <= degree <= ZERO_COMBINATION_MAX && return @inbounds ZERO_COMBINATIONS[degree - ZERO_COMBINATION_MIN + 1]
    return Combination(Int(degree), Int32[], Int[])
end
# The zero combination of a degree is one shared object: a `Combination` is never changed in place (every operation builds new vectors), and the memo tables of
# a large tower hold tens of millions of zero results, each of which would cost about 150 bytes as its own object.
const ZERO_COMBINATION_MIN = -2
const ZERO_COMBINATION_MAX = 255
const ZERO_COMBINATIONS = Combination[Combination(d, Int32[], Int[]) for d in ZERO_COMBINATION_MIN:ZERO_COMBINATION_MAX]

"""
    term_combination(degree, id, cff = 1) -> Combination

The combination `cff * g_id`; zero if `cff == 0`.
"""
term_combination(degree::Integer, id::Integer, cff::Integer = 1) =
    iszero(cff) ? zero_combination(degree) : Combination(Int(degree), Int32[id], Int[cff])

"""
    combination_from_terms(degree, ids, coefficients) -> Combination

Normalise arbitrary terms: sort by id, add the coefficients of equal ids, drop zeros. Overflow throws.
"""
function combination_from_terms(degree::Integer, ids::AbstractVector{<:Integer}, coefficients::AbstractVector{<:Integer})
    length(ids) == length(coefficients) || throw(DimensionMismatch("ids and cffs differ in length"))
    p = sortperm(ids)
    oi = Int32[]; oc = Int[]
    for k in p
        i = Int32(ids[k]); c = Int(coefficients[k])
        if !isempty(oi) && oi[end] == i
            oc[end] = checked_add(oc[end], c)
        else
            push!(oi, i); push!(oc, c)
        end
    end
    keep = findall(!iszero, oc)
    length(keep) == length(oc) || (oi = oi[keep]; oc = oc[keep])
    return Combination(Int(degree), oi, oc)
end

"""
    check_combination(c)

Throw `ArgumentError` unless the ids of `c` are strictly ascending and every coefficient is non-zero.
"""
function check_combination(c::Combination)
    length(c.ids) == length(c.coefficients) || throw(ArgumentError("ids and cffs differ in length"))
    for k in eachindex(c.ids)
        iszero(c.coefficients[k]) && throw(ArgumentError("zero coefficient at id $(c.ids[k])"))
        k > 1 && !(c.ids[k - 1] < c.ids[k]) && throw(ArgumentError("ids not strictly ascending at position $k"))
    end
    return c
end

"The coefficient of generator `id` in `c` (0 if absent)."
function coeff(c::Combination, id::Integer)
    k = searchsortedfirst(c.ids, Int32(id))
    return k <= length(c.ids) && c.ids[k] == id ? c.coefficients[k] : 0
end

"""
    negate_combination(c) -> Combination

The combination `-c`.
"""
negate_combination(c::Combination) = Combination(c.degree, c.ids, map(checked_neg, c.coefficients))

"""
    n_combination(n, c) -> Combination

The scalar multiple `n * c`; `n = 0` gives the zero combination.
"""
function n_combination(n::Integer, c::Combination)
    n == 1 && return c
    iszero(n) && return zero_combination(c.degree)
    return Combination(c.degree, c.ids, [checked_mul(Int(n), k) for k in c.coefficients])
end

"""
    tight(c::Combination) -> Combination

`c` with vectors that have no spare capacity (a vector shrunk by `resize!`, as `merge_combination` does after dropping cancelled terms, keeps its memory); `c` itself if it
is already tight (within a quarter plus two).
"""
function tight(c::Combination)
    n = length(c.ids)
    n == 0 && return c
    (length(c.ids.ref.mem) <= n + (n >> 2) + 2 && length(c.coefficients.ref.mem) <= n + (n >> 2) + 2) && return c
    return Combination(c.degree, copy(c.ids), copy(c.coefficients))
end

# An estimate of the heap bytes of a combination (the header, two arrays with their memory, the data); the shared zero combinations cost nothing.
combination_bytes(c::Combination) = isempty(c.ids) ? 0 : 144 + ((4 * length(c.ids) + 15) & ~15) + ((8 * length(c.coefficients) + 15) & ~15)

# a + s*b by a sorted merge, s in (1, -1) (the shared body of `add_combinations` and `subtract_combinations`)
function merge_combination(a::Combination, b::Combination, s::Int)
    a.degree == b.degree || throw(ArgumentError("combinations of different degrees: $(a.degree) and $(b.degree)"))
    isempty(b.ids) && return a
    isempty(a.ids) && return s == 1 ? b : negate_combination(b)
    na, nb = length(a.ids), length(b.ids)
    oi = Vector{Int32}(undef, na + nb); oc = Vector{Int}(undef, na + nb)
    i = j = k = 1
    @inbounds while i <= na || j <= nb          # i <= na, j <= nb, k <= na + nb on every access; length(coefficients) == length(ids) (the constructor checks it)
        if j > nb || (i <= na && a.ids[i] < b.ids[j])
            oi[k] = a.ids[i]; oc[k] = a.coefficients[i]; i += 1; k += 1
        elseif i > na || b.ids[j] < a.ids[i]
            oi[k] = b.ids[j]; oc[k] = s == 1 ? b.coefficients[j] : checked_neg(b.coefficients[j]); j += 1; k += 1
        else
            v = s == 1 ? checked_add(a.coefficients[i], b.coefficients[j]) : checked_sub(a.coefficients[i], b.coefficients[j])
            if v != 0
                oi[k] = a.ids[i]; oc[k] = v; k += 1
            end
            i += 1; j += 1
        end
    end
    resize!(oi, k - 1); resize!(oc, k - 1)
    return Combination(a.degree, oi, oc)
end

"""
    add_combinations(a, b) -> Combination

The sum `a + b` (same degree), by a sorted merge.
"""
add_combinations(a::Combination, b::Combination) = merge_combination(a, b, 1)

"""
    subtract_combinations(a, b) -> Combination

The difference `a - b` (same degree), by a sorted merge.
"""
subtract_combinations(a::Combination, b::Combination) = merge_combination(a, b, -1)

"""
    lincomb(degree, cs, ns) -> Combination

The combination `sum(ns[k] * cs[k])` of degree `degree`, by one concatenate-sort-combine pass (not pairwise merges).
"""
function lincomb(degree::Integer, cs::AbstractVector{Combination}, ns::AbstractVector{<:Integer})
    length(cs) == length(ns) || throw(DimensionMismatch("cs and ns differ in length"))
    total = 0
    for c in cs
        c.degree == degree || throw(ArgumentError("combination of degree $(c.degree) in a sum of degree $degree"))
        total += length(c)
    end
    ids = Vector{Int32}(undef, total); coefficients = Vector{Int}(undef, total)
    k = 0
    for (c, n) in zip(cs, ns)
        for (i, v) in terms(c)
            k += 1; ids[k] = i; coefficients[k] = checked_mul(Int(n), v)
        end
    end
    return combination_from_terms(degree, ids, coefficients)
end

"""
    add_combinations!(degree, cs) -> Combination

The sum of a list of combinations of degree `degree`.
"""
add_combinations!(degree::Integer, cs::AbstractVector{Combination}) = lincomb(degree, cs, ones(Int, length(cs)))
