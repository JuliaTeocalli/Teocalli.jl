# SPDX-License-Identifier: GPL-3.0-or-later
# The coefficient width of the linear-algebra layer: sparse elimination, the dense remainder, the lift of representatives, the lattices of the spectral
# sequence. It runs in `Int` first; an `OverflowError` of this layer reruns it in `Int128`, then in `BigInt`. `Combination` coefficients, morphism values, the cocycle values and the
# invariant factors of an `AbelianGroup` stay `Int`: a result that does not fit is an `OverflowError` after the widest run (`narrow_int`), and `homotopy_groups` reports it as the
# status `:overflow`.
# Method: retry with a wider machine integer on a checked-arithmetic overflow; ref: none.

import Base.Checked: checked_add, checked_mul, checked_neg
import Base.ScopedValues: ScopedValue, with

"The widths of the linear-algebra layer, narrowest first."
const COEFF_TYPES = (Int, Int128, BigInt)

"The width the linear-algebra layer is running in (`Int` unless a retry widened it)."
const COEFFS = ScopedValue{DataType}(Int)

"Test hook: the widths whose runs throw an `OverflowError` at their start (`inject_overflow(T)`); empty in production."
const INJECT_OVERFLOW = ScopedValue{Tuple{Vararg{DataType}}}(())

"The widest width used since the owner (`homotopy_groups`, per degree) reset it: an index into `COEFF_TYPES`."
const ACTIVE_WIDTH = ScopedValue{Union{Nothing,Threads.Atomic{Int}}}(nothing)

width_name(T::DataType) = T === Int ? :Int : T === Int128 ? :Int128 : T === BigInt ? :BigInt : Symbol(T)
width_index(T::DataType) = something(findfirst(==(T), COEFF_TYPES), 0)

# checked arithmetic in the width T (BigInt cannot overflow)
cadd(a::T, b::T) where {T<:Union{Int,Int128}} = checked_add(a, b)
cmul(a::T, b::T) where {T<:Union{Int,Int128}} = checked_mul(a, b)
cneg(a::T) where {T<:Union{Int,Int128}} = checked_neg(a)
cadd(a::BigInt, b::BigInt) = a + b
cmul(a::BigInt, b::BigInt) = a * b
cneg(a::BigInt) = -a

"A value of the layer, narrowed to `Int` (the width of `Cmbn`, cocycle values and group invariants); thrown as `NarrowOverflow` so that no wider retry is made."
struct NarrowOverflow <: Exception
    msg::String
end
narrow_int(x::Int, what::AbstractString) = x
function narrow_int(x::Integer, what::AbstractString)
    typemin(Int) <= x <= typemax(Int) || throw(NarrowOverflow("$what = $x does not fit in Int"))
    return Int(x)
end

function inject_check(T::DataType)
    T in INJECT_OVERFLOW[] && throw(OverflowError("injected overflow in the $(width_name(T)) run (test hook)"))
    return nothing
end

"Record that a run needed the width `T` (for the degree's `coefficients`)."
function note_width(T::DataType)
    w = ACTIVE_WIDTH[]
    w === nothing && return nothing
    i = width_index(T)
    while true
        cur = w[]
        i <= cur && return nothing
        Threads.atomic_cas!(w, cur, i) == cur && return nothing
    end
end

"""
    widen_retry(f) -> result of f(T)

Run `f(T)` in the current width (`Int` by default), and again in the next width after each `OverflowError`, up to `BigInt`; the one that finishes is returned and noted by
`note_width`. A `NarrowOverflow` (a result that cannot be stored as `Int`, whatever the width) is rethrown as an `OverflowError` at once, without a retry. An `OverflowError` from
`BigInt` propagates. Put the part of a computation that is not in this layer (the `Combination` and morphism arithmetic) outside `f`, or its overflows are rerun for nothing.

**Method.** Retry with a wider machine integer.
"""
function widen_retry(f)
    start = max(width_index(COEFFS[]), 1)
    for i in start:length(COEFF_TYPES)
        T = COEFF_TYPES[i]
        try
            r = with(() -> f(T), COEFFS => T)
            i > 1 && note_width(T)
            return r
        catch e
            e isa NarrowOverflow && throw(OverflowError(e.msg))
            (e isa OverflowError && i < length(COEFF_TYPES)) || rethrow()
        end
    end
end
