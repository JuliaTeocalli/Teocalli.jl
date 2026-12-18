# SPDX-License-Identifier: GPL-3.0-or-later
# Cartesian products of simplicial sets, with simplices in normal form (a pair of degenerated nondegenerate simplices
# with no common degeneracy).
#
# Conventions: a nondegenerate simplex of dimension n of X x Y is a pair of abstract simplices of dimension n,
# (s_degeneracy1 g1, s_degeneracy2 g2) with g1, g2 nondegenerate and no degeneracy in common: degeneracy1 AND degeneracy2 = 0 (the operators are
# bit patterns, Degeneracies.jl). Its faces are the componentwise faces; a degeneracy common to both components is moved out
# (the highest common bit first, deleted from both operators by `remove_bit`), which makes the face degenerate. The
# generators of dimension n are ordered by (degeneracy1, degeneracy2, g1, g2) lexicographically with the integers compared numerically; the
# pairs of operators are the disjoint ones within the n bits of `mask(n)`; the base point is (0, base_point1, 0, base_point2).
#
# Implementation: `ProductSimplex{G,H}` is parametric (isbits for isbits components); the face is computed from the faces of the
# components through `face` on the abstract simplices (s_degeneracy1 g1) and (s_degeneracy2 g2) of dimension n; there is no
# separate iterated-face function (boundaries do not need one); each call builds a new product (no lookup of an existing object);
# there is no Cartesian product of simplicial morphisms; `maxdeg` is the smaller of the two.

"A simplex of a Cartesian product: `s_degeneracy1 g1` in the first factor and `s_degeneracy2 g2` in the second, with `degeneracy1 & degeneracy2 == 0`."
struct ProductSimplex{G,H}
    degeneracy1::Int
    g1::G
    degeneracy2::Int
    g2::H
end
# equality and hash by content: the generators of a factor may be vectors (K(Z,1)) or ClassifyingSimplex structures, for which the default `==` is identity
Base.:(==)(a::ProductSimplex, b::ProductSimplex) = a.degeneracy1 == b.degeneracy1 && a.degeneracy2 == b.degeneracy2 && a.g1 == b.g1 && a.g2 == b.g2
Base.hash(a::ProductSimplex, h::UInt) = hash(a.g2, hash(a.g1, hash(a.degeneracy2, hash(a.degeneracy1, hash(:ProductSimplex, h)))))
Base.show(io::IO, c::ProductSimplex) = print(io, "<CrPr ", degeneracy_int_ext(c.degeneracy1), " ", c.g1, " ", degeneracy_int_ext(c.degeneracy2), " ", c.g2, ">")

"""
    remove_bit(n, i) -> Int

`n` with bit `i` deleted, the higher bits moving down by one.
"""
function remove_bit(n::Integer, i::Integer)
    n >= 0 && i >= 0 || throw(ArgumentError("remove_bit: negative argument"))
    cut = 1 << Int(i)
    quotient, remainder = divrem(Int(n), cut)
    return ((quotient >> 1) << Int(i)) + remainder
end

"""
    extract_common_degeneracy(degeneracy1, degeneracy2) -> (degeneracy, degeneracy1', degeneracy2')

The common degeneracies `degeneracy = degeneracy1 & degeneracy2` and the two operators with them removed, from the highest common bit down.
"""
function extract_common_degeneracy(degeneracy1::Integer, degeneracy2::Integer)
    degeneracy = Int(degeneracy1) & Int(degeneracy2)
    d1 = Int(degeneracy1); d2 = Int(degeneracy2)
    for i in (Base.top_set_bit(degeneracy) - 1):-1:0
        if (degeneracy >> i) & 1 == 1
            d1 = remove_bit(d1, i); d2 = remove_bit(d2, i)
        end
    end
    return degeneracy, d1, d2
end

"""
    cartesian_basis(X, Y, n) -> Vector{ProductSimplex{G,H}}

The nondegenerate simplices of dimension `n` of `X x Y` (effective factors), in the order (degeneracy1, degeneracy2, g1, g2) with the
generators in the order of their basis lists. The result is sorted in the order of `cartesian_lt`.
"""
function cartesian_basis(X::SimplicialSet{G}, Y::SimplicialSet{H}, n::Integer) where {G,H}
    out = ProductSimplex{G,H}[]
    n < 0 && return out
    full = mask(n)
    for degeneracy1 in 0:full
        gs1 = collect(G, X.basis(n - count_ones(degeneracy1)))
        isempty(gs1) && continue
        free = full & ~degeneracy1
        sub = 0                                   # the submasks of `free`, ascending
        while true
            gs2 = collect(H, Y.basis(n - count_ones(sub)))
            # memory and time checks: without them this loop can build a basis of tens of GiB in one call (e.g. the product of K(Z/9,2) and its fibre)
            length(gs1) * length(gs2) > 50_000 && check_dense_bytes(length(gs1) * length(gs2) * sizeof(ProductSimplex{G,H}), "the basis of a Cartesian product")
            for g1 in gs1
                check_budget("the basis of a Cartesian product")
                for g2 in gs2
                    push!(out, ProductSimplex{G,H}(degeneracy1, g1, sub, g2))
                end
            end
            sub == free && break
            sub = (sub - free) & free             # the next submask of `free`
        end
    end
    return out
end

"""
    cartesian_lt(X, Y, a, b) -> Bool

The order of the generators of `X x Y`: (degeneracy1, degeneracy2, g1, g2) lexicographic, the operators as integers.
"""
function cartesian_lt(X::SimplicialSet, Y::SimplicialSet, a::ProductSimplex, b::ProductSimplex)
    a.degeneracy1 != b.degeneracy1 && return a.degeneracy1 < b.degeneracy1
    a.degeneracy2 != b.degeneracy2 && return a.degeneracy2 < b.degeneracy2
    X.lt(a.g1, b.g1) && return true
    X.lt(b.g1, a.g1) && return false
    return Y.lt(a.g2, b.g2)
end

"""
    abstract_simplex_acrpr(a1, a2) -> AbstractSimplex{ProductSimplex{G,H}}

The pair of abstract simplices of the same dimension as an abstract simplex of the product: the common degeneracies are moved out.
"""
function abstract_simplex_acrpr(a1::AbstractSimplex{G}, a2::AbstractSimplex{H}) where {G,H}
    degeneracy, d1, d2 = extract_common_degeneracy(a1.degeneracy, a2.degeneracy)
    return AbstractSimplex{ProductSimplex{G,H}}(degeneracy, ProductSimplex{G,H}(d1, a1.geometric_simplex, d2, a2.geometric_simplex))
end

"""
    cartesian_face(X, Y, i, m, c) -> AbstractSimplex{ProductSimplex{G,H}}

``d_{i}`` of the nondegenerate simplex `c` of dimension `m` of `X x Y`: the componentwise faces, with the common degeneracies moved out.
"""
cartesian_face(X::SimplicialSet{G}, Y::SimplicialSet{H}, i::Integer, m::Integer, c::ProductSimplex{G,H}) where {G,H} =
    abstract_simplex_acrpr(face(X, i, AbstractSimplex{G}(c.degeneracy1, c.g1), m), face(Y, i, AbstractSimplex{H}(c.degeneracy2, c.g2), m))

"""
    cartesian_product(X, Y) -> SimplicialSet{ProductSimplex{G,H}}

The Cartesian product of two simplicial sets. Effective iff both are.

Pass `effective = false` to leave the product locally effective (no list of its generators) although the factors are effective: its
basis has size about the product of theirs, and the effective homology of ``K(\\pi, n)`` never needs it.

**Method.** Product of simplicial sets.

**Reference.** May, "Simplicial objects in algebraic topology" (1967).
"""
function cartesian_product(X::SimplicialSet{G}, Y::SimplicialSet{H}; effective::Bool = true) where {G,H}
    X.base_point === nothing && throw(ArgumentError("cartesian_product: $(X.name) has no base point"))
    Y.base_point === nothing && throw(ArgumentError("cartesian_product: $(Y.name) has no base point"))
    basis = (effective && is_effective(X) && is_effective(Y)) ? (n -> cartesian_basis(X, Y, n)) : nothing
    return simplicial_set(ProductSimplex{G,H}; face = (i, m, c) -> cartesian_face(X, Y, i, m, c), basis = basis, lt = (a, b) -> cartesian_lt(X, Y, a, b),
                          base_point = ProductSimplex{G,H}(0, X.base_point, 0, Y.base_point), maxdeg = min(X.maxdeg, Y.maxdeg),
                          name = "$(X.name)x$(Y.name)", info = (:cartesian_product, X, Y))
end

"""
    cartesian_product_counts(nx, ny, n) -> Int

The number of nondegenerate `n`-simplices of `X x Y` from the numbers `nx[p + 1]`, `ny[q + 1]` of those of `X` and `Y`:
`sum_{p,q} nx_p ny_q C(n, p) C(p, n - q)` (choose the `n - p` degeneracy positions of the first factor among `n`, then the `n - q`
of the second among the remaining `p`).

**Method.** Counting the pairs of disjoint degeneracy operators of `cartesian_basis`.
"""
function cartesian_product_counts(nx::AbstractVector{<:Integer}, ny::AbstractVector{<:Integer}, n::Integer)
    total = 0
    for p in 0:n, q in 0:n
        (p + 1 <= length(nx) && q + 1 <= length(ny)) || continue
        n - q <= p || continue
        total += nx[p + 1] * ny[q + 1] * binomial(n, p) * binomial(p, n - q)
    end
    return total
end
