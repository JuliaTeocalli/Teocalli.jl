# SPDX-License-Identifier: GPL-3.0-or-later
# The loop space of a simplicial set: Kan's loop group GX, a locally effective simplicial group, with simplices as reduced words
# of powers of simplices of X; an n-fold loop space iterates the construction.
#
# Kan's loop group: (GX)_n is the free group on the simplices of X_{n+1} modulo the relation `s_n x = 1` (and the base point of X is the unit); a simplex of GX is a reduced word
# x_1^{e_1} ... x_k^{e_k} (a `LoopPower` is a power of a simplex of X of dimension n + 1, with its degeneracy operator `degeneracy`: adjacent powers of the same simplex are merged and a power
# with exponent 0 removed, `apowr_niloop`). The face d_i, i < n, is the face of each letter (a letter whose face is degenerate on the last coordinate, bit n - 1 of the operator, is the unit);
# the last face d_n sends a letter x^e to (d_{n+1} x)^{-1} (d_n x) with the exponent expanded (`apowr_lastface4`). Degeneracy operators common to all the letters are
# stored outside the loop: a loop of dimension n is an abstract simplex `AbstractSimplex(degeneracy, Loop)` (`normalize_loop`). The product is the concatenation with cancellation of the middle letters,
# the inverse reverses the word and negates the exponents.
#
# Implementation: (1) generators are `Loop{G}` values compared by content, with the letters in a vector (generators of X are compared by `==`); (2) the
# degeneracy operator of a letter is a plain integer bit pattern, checked (an Int, 63 bits: the bits above 62 do not exist); (3) there is no iterated-face
# function (the twisted products do not use one); (4) the loop space is locally effective, whether X is effective or not.

"A power of a simplex of X: the abstract simplex `(degeneracy, geometric_simplex)` and the exponent `expn`."
struct LoopPower{G}
    degeneracy::Int
    geometric_simplex::G
    expn::Int
end
Base.:(==)(a::LoopPower, b::LoopPower) = a.degeneracy == b.degeneracy && a.expn == b.expn && a.geometric_simplex == b.geometric_simplex
Base.hash(a::LoopPower, h::UInt) = hash(a.geometric_simplex, hash(a.expn, hash(a.degeneracy, hash(:LoopPower, h))))

"A simplex of the loop group: a reduced word of `LoopPower`s; the empty word is the unit."
struct Loop{G}
    list::Vector{LoopPower{G}}
end
Base.:(==)(a::Loop, b::Loop) = a.list == b.list
Base.hash(a::Loop, h::UInt) = hash(a.list, hash(:Loop, h))
Base.show(io::IO, a::Loop) = print(io, "<Loop", join(["[" * (p.degeneracy == 0 ? "" : "s$(p.degeneracy) ") * "$(p.geometric_simplex)" * (p.expn == 1 ? "" : "^$(p.expn)") * "]" for p in a.list]), ">")
function Base.isless(a::Loop, b::Loop)
    for (x, y) in zip(a.list, b.list)
        x.degeneracy != y.degeneracy && return x.degeneracy < y.degeneracy
        x.geometric_simplex != y.geometric_simplex && return isless(x.geometric_simplex, y.geometric_simplex)
        x.expn != y.expn && return x.expn < y.expn
    end
    return length(a.list) < length(b.list)
end

"""
    degeneracy_div(d1, d2) -> Int

`d1` with the bits of `d2` divided out (the inverse of `degeneracy_compose(d2, ·)`): the bit `i` of `d2` removes the bit `i` of the running result, from the highest bit down.
"""
function degeneracy_div(d1::Integer, d2::Integer)
    d1 = Int(d1)
    for indx in (8 * sizeof(Int) - 1 - leading_zeros(Int(d2))):-1:0
        (Int(d2) >> indx) & 1 == 1 && (d1 = remove_bit(d1, indx))
    end
    return d1
end

"The unit of the loop group: the empty word (fully degenerate in each dimension)."
null_loop(::Type{G}) where {G} = Loop{G}(LoopPower{G}[])

"""
    normalize_loop(dimension, niloop) -> AbstractSimplex{Loop{G}}

The simplex of the loop group of dimension `dimension` given by the word `niloop` (letters with arbitrary operators): a common degeneracy operator is taken out of the letters.
"""
function normalize_loop(dimension::Integer, niloop::Vector{LoopPower{G}}) where {G}
    isempty(niloop) && return AbstractSimplex{Loop{G}}(mask(dimension), null_loop(G))
    degeneracy = niloop[1].degeneracy
    for a in niloop; degeneracy &= a.degeneracy; end
    degeneracy == 0 && return AbstractSimplex{Loop{G}}(0, Loop{G}(niloop))
    return AbstractSimplex{Loop{G}}(degeneracy, Loop{G}(LoopPower{G}[LoopPower{G}(degeneracy_div(a.degeneracy, degeneracy), a.geometric_simplex, a.expn) for a in niloop]))
end

"The letters of an abstract simplex of the loop group with the operator of the simplex composed in."
unnormalize_loop(a::AbstractSimplex{Loop{G}}) where {G} = LoopPower{G}[LoopPower{G}(degeneracy_compose(a.degeneracy, p.degeneracy), p.geometric_simplex, p.expn) for p in a.geometric_simplex.list]

"The word `apowr` followed by `niloop`, the powers of one simplex merged: the (reversed) word `niloop` grows at its front."
function apowr_niloop(apowr::LoopPower{G}, niloop::Vector{LoopPower{G}}) where {G}
    isempty(niloop) && return LoopPower{G}[apowr]
    a2 = niloop[1]
    (apowr.degeneracy == a2.degeneracy && apowr.geometric_simplex == a2.geometric_simplex) || return vcat(LoopPower{G}[apowr], niloop)
    e = a2.expn + apowr.expn
    e == 0 && return niloop[2:end]
    return vcat(LoopPower{G}[LoopPower{G}(a2.degeneracy, a2.geometric_simplex, e)], niloop[2:end])
end

"The face `d_indx` (`indx < dimension`) of a letter, or `nothing` if it is the unit."
function apowr_face4(X::SimplicialSet{G}, indx::Integer, dimension::Integer, ap::LoopPower{G}) where {G}
    f = face(X, indx, AbstractSimplex{G}(ap.degeneracy, ap.geometric_simplex), dimension + 1)
    ((f.degeneracy >> (dimension - 1)) & 1 == 1) && return nothing
    return LoopPower{G}(f.degeneracy, f.geometric_simplex, ap.expn)
end

"The last face `d_dimension` of a letter, as a word."
function apowr_lastface4(X::SimplicialSet{G}, dimension::Integer, ap::LoopPower{G}) where {G}
    a = AbstractSimplex{G}(ap.degeneracy, ap.geometric_simplex)
    fn = face(X, dimension, a, dimension + 1); fn1 = face(X, dimension + 1, a, dimension + 1)
    b1 = (fn.degeneracy >> (dimension - 1)) & 1 == 1
    b2 = (fn1.degeneracy >> (dimension - 1)) & 1 == 1
    if b1
        b2 && return LoopPower{G}[]
        return LoopPower{G}[LoopPower{G}(fn1.degeneracy, fn1.geometric_simplex, -ap.expn)]
    elseif b2
        return LoopPower{G}[LoopPower{G}(fn.degeneracy, fn.geometric_simplex, ap.expn)]
    end
    (fn.degeneracy == fn1.degeneracy && fn.geometric_simplex == fn1.geometric_simplex) && return LoopPower{G}[]
    a1 = LoopPower{G}(fn.degeneracy, fn.geometric_simplex, 1); a1i = LoopPower{G}(fn.degeneracy, fn.geometric_simplex, -1)
    a2 = LoopPower{G}(fn1.degeneracy, fn1.geometric_simplex, 1); a2i = LoopPower{G}(fn1.degeneracy, fn1.geometric_simplex, -1)
    out = LoopPower{G}[]
    if ap.expn > 0
        for _ in 1:ap.expn; push!(out, a2i, a1); end
    else
        for _ in 1:-ap.expn; push!(out, a1i, a2); end
    end
    return out
end

"""
    loop_face(X) -> Function

`(indx, dimension, loop) -> AbstractSimplex`, the faces of the loop group of `X` (the faces of the letters, the last one expanded), as above.
"""
function loop_face(X::SimplicialSet{G}) where {G}
    return function (indx, dimension, loop::Loop{G})
        rslt = LoopPower{G}[]
        if indx < dimension
            for ap in loop.list
                lf = apowr_face4(X, indx, dimension, ap)
                lf === nothing || (rslt = apowr_niloop(lf, rslt))
            end
        else
            for ap in loop.list, lf in apowr_lastface4(X, dimension, ap)
                rslt = apowr_niloop(lf, rslt)
            end
        end
        return normalize_loop(dimension - 1, reverse(rslt))
    end
end

"The inverse of a nondegenerate simplex of the loop group."
loop_grin(::SimplicialSet{G}) where {G} = (dimension, loop::Loop{G}) ->
    AbstractSimplex{Loop{G}}(0, Loop{G}(LoopPower{G}[LoopPower{G}(p.degeneracy, p.geometric_simplex, -p.expn) for p in reverse(loop.list)]))

"The product of the two components of a simplex of `GX x GX`: the words concatenated, the facing powers of one simplex merged."
function loop_group_multiplication(::SimplicialSet{G}) where {G}
    return function (dimension, c)
        n1 = reverse(unnormalize_loop(AbstractSimplex{Loop{G}}(c.degeneracy1, c.g1)))
        n2 = unnormalize_loop(AbstractSimplex{Loop{G}}(c.degeneracy2, c.g2))
        while !isempty(n1) && !isempty(n2)
            a1 = n1[1]; a2 = n2[1]
            (a1.degeneracy == a2.degeneracy && a1.geometric_simplex == a2.geometric_simplex) || break
            e = a1.expn + a2.expn
            if e == 0
                n1 = n1[2:end]; n2 = n2[2:end]
            else
                n1 = n1[2:end]
                n2 = vcat(LoopPower{G}[LoopPower{G}(a2.degeneracy, a2.geometric_simplex, e)], n2[2:end])
                break
            end
        end
        return normalize_loop(dimension, vcat(reverse(n1), n2))
    end
end

"""
    loop_space(X) -> SimplicialGroup{Loop{G}}

The loop group GX of the simplicial set `X` (one vertex): locally effective, with the base point the empty word. `loop_space(G::SimplicialGroup)` is the loop space of its underlying set,
and `loop_space(X, n)` the `n`-fold loop space.

**Method.** Kan's loop group.

**Reference.** May, "Simplicial objects in algebraic topology" (1967).
"""
function loop_space(X::SimplicialSet{G}; name::AbstractString = "G($(X.name))") where {G}
    X.base_point === nothing && throw(ArgumentError("loop_space: $(X.name) has no base point"))
    if is_effective(X)
        length(X.basis(0)) == 1 || throw(ArgumentError("loop_space: $(X.name) has $(length(X.basis(0))) vertices; Kan's loop group is for a simplicial set with one vertex"))
    end
    S = simplicial_set(Loop{G}; face = loop_face(X), basis = nothing, lt = isless, base_point = null_loop(G), name = name)
    return simplicial_group(S, loop_group_multiplication(X); grin = loop_grin(X), name = name)
end
loop_space(G::SimplicialGroup; kw...) = loop_space(G.set; kw...)
function loop_space(X, n::Integer)
    n >= 1 || throw(ArgumentError("loop_space: n = $n < 1"))
    return n == 1 ? loop_space(X) : loop_space(loop_space(X), n - 1)
end
