# SPDX-License-Identifier: GPL-3.0-or-later
# Abstract simplices and the encoding of degeneracy operators as bit patterns, with their composition and the faces
# of degenerate simplices by the simplicial identities.
#
# Encoding: an abstract simplex is a nondegenerate generator `geometric_simplex` of dimension m with a degeneracy operator `degeneracy`, an
# integer whose bit i means the degeneracy eta_i; the external form is the strictly decreasing list (i1 > ... > ik) of the bits, for
# eta_i1 ... eta_ik applied to geometric_simplex. The simplex has dimension m + k. In terms of the monotone surjection sigma: [n] -> [m] with
# n = m + k that it stands for, bit j is set iff sigma(j) = sigma(j + 1). `mask(n)` = 2^n - 1 is the fully degenerate operator
# eta_{n-1} ... eta_0 (on a vertex it gives the n-simplex). Worked example: eta_2 eta_0 is 5, and d_0 .. d_4 of it
# (`dlop_degeneracy`) give 2, 2, 1, 1 and 5 with residual face index 2 on the generator.
#
# Implementation: `AbstractSimplex` is a parametric immutable struct (isbits when the generator is); an operator is an Int (64 bits);
# only the non-negativity of `degeneracy` is checked; the list form is a Vector.

"An abstract simplex: the degeneracy operator `degeneracy` (bit i = eta_i) applied to the nondegenerate generator `geometric_simplex`."
struct AbstractSimplex{G}
    degeneracy::Int
    geometric_simplex::G
end
Base.:(==)(a::AbstractSimplex, b::AbstractSimplex) = a.degeneracy == b.degeneracy && a.geometric_simplex == b.geometric_simplex
Base.hash(a::AbstractSimplex, h::UInt) = hash(a.geometric_simplex, hash(a.degeneracy, hash(:AbstractSimplex, h)))
Base.show(io::IO, a::AbstractSimplex) = print(io, "<AbSm ", isempty(degeneracy_int_ext(a.degeneracy)) ? "-" : join(degeneracy_int_ext(a.degeneracy), "-"), " ", a.geometric_simplex, ">")

"`true` iff the simplex is degenerate."
is_degenerate(a::AbstractSimplex) = a.degeneracy > 0

"`2^n - 1`: the operator eta_{n-1} ... eta_0."
mask(n::Integer) = (1 << Int(n)) - 1

"""
    degeneracy_ext_int(ext) -> Int

The integer of the strictly decreasing list `ext`.
"""
function degeneracy_ext_int(ext::AbstractVector{<:Integer})
    all(i -> ext[i] > ext[i + 1], 1:length(ext) - 1) || throw(ArgumentError("degeneracy_ext_int: $ext is not strictly decreasing"))
    all(>=(0), ext) || throw(ArgumentError("degeneracy_ext_int: negative index in $ext"))
    d = 0
    for i in ext
        d = xor(d, 1 << Int(i))
    end
    return d
end

"""
    degeneracy_int_ext(degeneracy) -> Vector{Int}

The strictly decreasing list of the bits of `degeneracy`.
"""
function degeneracy_int_ext(degeneracy::Integer)
    degeneracy >= 0 || throw(ArgumentError("degeneracy_int_ext: $degeneracy is not a degeneracy operator"))
    return Int[i for i in 62:-1:0 if (degeneracy >> i) & 1 == 1]
end

"""
    degeneracy_compose1(i, degeneracy) -> Int

`eta_i o degeneracy`: the bits of `degeneracy` from `i` up move up by one, and bit `i` is set.
"""
function degeneracy_compose1(i::Integer, degeneracy::Integer)
    share = -1 << Int(i)
    return xor(xor((share & degeneracy) << 1, 1 << Int(i)), degeneracy & ~share)
end

"""
    degeneracy_compose(d1, d2) -> Int

`d1 o d2`, `d1` the outer operator, `d2` applied first (as `nondegenerate(d1, a)` on a simplex `a` with operator `d2`).
"""
function degeneracy_compose(d1::Integer, d2::Integer)
    degeneracy = 0; bmark = 0; d1 = Int(d1); d2 = Int(d2)
    while true
        d1 == 0 && return xor(degeneracy, d2 << bmark)
        d2 == 0 && return xor(degeneracy, d1 << bmark)
        if iseven(d1)
            isodd(d2) && (degeneracy += 1 << bmark)
            d2 >>= 1
        else
            degeneracy += 1 << bmark
        end
        d1 >>= 1
        bmark += 1
    end
end

"""
    dlop_degeneracy(i, degeneracy) -> (Int, Union{Int,Nothing})

The face ``d_{i}`` of a degenerate simplex with operator `degeneracy`: the new operator, and the index of the face still to apply to the
generator, or `nothing` if the simplicial identities cancel it (bit `i` or bit `i - 1` of `degeneracy` is set).
"""
function dlop_degeneracy(i::Integer, degeneracy::Integer)
    i = Int(i); degeneracy = Int(degeneracy)
    if (degeneracy >> i) & 1 == 1
        share = -1 << i
        return xor(share & (degeneracy >> 1), degeneracy & ~share), nothing
    end
    if i > 0 && (degeneracy >> (i - 1)) & 1 == 1
        share = (-1 << i) >> 1
        return xor(share & (degeneracy >> 1), degeneracy & ~share), nothing
    end
    share = -1 << i
    right = degeneracy & ~share
    return xor(right, share & (degeneracy >> 1)), i - count_ones(right)
end

"""
    nondegenerate(degeneracy, a::AbstractSimplex) -> AbstractSimplex

`a` with the degeneracy operator `degeneracy` applied on top.
"""
nondegenerate(degeneracy::Integer, a::AbstractSimplex{G}) where {G} = AbstractSimplex{G}(degeneracy_compose(degeneracy, a.degeneracy), a.geometric_simplex)     # keeps the generator type (a Union for the generators of a pushout)

"`eta_i` applied to `a`."
degenerate1(i::Integer, a::AbstractSimplex{G}) where {G} = AbstractSimplex{G}(degeneracy_compose1(i, a.degeneracy), a.geometric_simplex)
