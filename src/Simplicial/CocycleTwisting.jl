# SPDX-License-Identifier: GPL-3.0-or-later
# The twisting functions of the Whitehead fibrations X -> K(pi, n-1) of a cocycle of degree n. The class is an n-cochain on X,
# `phi(g)` its integer value on the nondegenerate n-simplex `g` (the class of the effective homology pulled back to the simplicial
# set; see `fundamental_cocycle`).
#
# Method: for a nondegenerate simplex sigma of dimension d >= n of X, the values of the cocycle on the C(d, n) n-faces of the
# standard simplex that contain one distinguished vertex (the keys `k` of `interesting_faces`) are the data of a map Delta^d -> K(pi, n); its
# twisting value tau(sigma) is the simplex of dimension d - 1 of K(pi, n-1) obtained by splitting the data on the parity of the key (the faces
# with `d_0` and without: c1, c2), subtracting c1 from c2 (on the even keys), and recursing in n (the head, `cocycle_gbar_head`). For n = 1 the
# simplex of K(pi, 1) is the bar of the values, in descending key order. For d < n, tau(sigma) is the base point; the extension to degenerate
# simplices is `tw_a_simplex_rule3`.
#
# Modulus: 0 is K(Z, .), 2 is K(Z/2, .), m >= 3 is K(Z/m, .); the values are reduced mod `modulus` on entry.
#
# Notes: (1) the cochain is a function `phi` of the simplex; (2) arithmetic is checked; (3) for Z/m at n = 1 the bar is built with
# `g_bar_abstract_simplex` on the elements of Z/m, so zeros of the bar are degeneracies; (4) the value of the class is the coefficient
# of the unique term of a degree 0 combination (`fundamental_cocycle`).

"The base point of K(pi, n), n >= 1: `Int[]` (K(Z,1), K(Z/m,1)), `0` (K(Z/2,1)), the empty `Gbar` of the base point of K(pi, n-1) above."
function kpi_identity(modulus::Integer, n::Integer)
    n >= 1 || throw(ArgumentError("kpi_identity: n = $n should be positive"))
    n == 1 && return modulus == 2 ? 0 : Int[]
    H = typeof(kpi_identity(modulus, n - 1))
    return ClassifyingSimplex{H}(AbstractSimplex{H}[])
end

"""
    fundamental_geometric_simplex(modulus, dimension, v) -> geometric_simplex

The simplex of dimension `dimension` of ``K(\\pi, d)`` with `d = dimension` that represents `v` times the fundamental class (a bar `[v]` of one element for `dimension = 1`; for K(``\\mathbb{Z}/2``,
1) the integer 1): the nondegenerate `(dimension-1)`-simplex of the same kind of ``K(\\pi, d - 1)`` with `d = dimension`, followed by the degenerate base points of dimensions
`dimension - 2, ..., 0`.
"""
function fundamental_geometric_simplex(modulus::Integer, dimension::Integer, v::Integer)
    dimension == 1 && return modulus == 2 ? 1 : Int[Int(v)]
    base_point = kpi_identity(modulus, dimension - 1)
    H = typeof(base_point)
    items = AbstractSimplex{H}[AbstractSimplex{H}(0, fundamental_geometric_simplex(modulus, dimension - 1, v))]
    for k in dimension - 2:-1:0
        push!(items, AbstractSimplex{H}(mask(k), base_point))
    end
    return ClassifyingSimplex{H}(items)
end

"""
    interesting_faces(B, small, high, geometric_simplex) -> Vector{Tuple{Int,AbstractSimplex}}

The `small`-faces of the nondegenerate simplex `geometric_simplex` of dimension `high` of `B` that the twisting uses, as `(k, face)` in ascending order of the key
`k` (a mask of `high` bits with `small` bits set; `C(high, small)` of them). For `small = high` the single entry is `(mask(high), geometric_simplex)`; otherwise the face
with key `k` is the face `high_k` of the entry with key ``k + 2^{i}`` of the `(small + 1)`-faces, `i` the lowest zero bit of `k`. The recursion uses the keys only as indices, not their geometric meaning.
"""
function interesting_faces(B::SimplicialSet{G}, small::Integer, high::Integer, geometric_simplex::G) where {G}
    small = Int(small); high = Int(high)
    small == high && return Tuple{Int,AbstractSimplex{G}}[(mask(high), AbstractSimplex{G}(0, geometric_simplex))]
    prev = Dict{Int,AbstractSimplex{G}}(interesting_faces(B, small + 1, high, geometric_simplex))
    out = Tuple{Int,AbstractSimplex{G}}[]
    for k in 0:mask(high) - 1
        count_ones(k) == small || continue
        i = trailing_ones(k)                        # the lowest zero bit
        idx = small + 1 - (i == 64 - leading_zeros(k) ? i + 1 : i)
        push!(out, (k, face(B, idx, prev[k + (1 << i)], small + 1)))
    end
    return out
end

"""
    geometric_simplex_cocycle(B, n, high, geometric_simplex, phi) -> Vector{Tuple{Int,Int}}

`(k, value)` for the `interesting_faces` of dimension `n` of `geometric_simplex`: the value of the cochain `phi` on the face (0 if it is degenerate).
"""
function geometric_simplex_cocycle(B::SimplicialSet{G}, n::Integer, high::Integer, geometric_simplex::G, phi::Function) where {G}
    return Tuple{Int,Int}[(k, f.degeneracy == 0 ? Int(phi(f.geometric_simplex)) : 0) for (k, f) in interesting_faces(B, n, high, geometric_simplex)]
end

reduce_value(modulus::Integer, v::Integer) = modulus == 0 ? Int(v) : mod(Int(v), modulus)

# the split of a cocycle on the n-faces of Delta^dimension into c1 (even keys, n-faces of Delta^(dimension-1)) and c2 (odd keys, (n-1)-faces), with the
# subtraction c2 -= c1 on the even keys of c2
function split_cocycle(modulus::Integer, c::Vector{Tuple{Int,Int}})
    c1 = Tuple{Int,Int}[(k >> 1, v) for (k, v) in c if iseven(k)]
    d1 = Dict{Int,Int}(c1)
    c2 = Tuple{Int,Int}[]
    for (k, v) in c
        isodd(k) || continue
        k2 = k >> 1
        push!(c2, (k2, iseven(k2) ? reduce_value(modulus, Base.checked_sub(v, d1[k2 + 1])) : v))
    end
    return c1, c2
end

"""
    cocycle_gbar(modulus, n, dimension, c) -> AbstractSimplex

The simplex of dimension `dimension` of ``K(\\pi, n)`` of the cocycle `c` (the `(k, value)` of `geometric_simplex_cocycle` for `n`-faces of ``\\Delta^{dimension}``).
"""
function cocycle_gbar(modulus::Integer, n::Integer, dimension::Integer, c::Vector{Tuple{Int,Int}})
    c = Tuple{Int,Int}[(k, reduce_value(modulus, v)) for (k, v) in c]
    if n == 1
        bar = Int[v for (_, v) in Iterators.reverse(c)]
        return modulus == 0 ? z_bar_abstract_simplex(bar) : modulus == 2 ? z2_bar_abstract_simplex(bar) : g_bar_abstract_simplex(modulus, bar)
    end
    if n == dimension
        v = c[1][2]
        H = typeof(kpi_identity(modulus, n))
        return v == 0 ? AbstractSimplex{H}(mask(dimension), kpi_identity(modulus, n)) : AbstractSimplex{H}(0, fundamental_geometric_simplex(modulus, dimension, v))
    end
    c1, c2 = split_cocycle(modulus, c)
    head = cocycle_gbar(modulus, n - 1, dimension - 1, c2)
    tail = cocycle_gbar(modulus, n, dimension - 1, c1)
    items = unnormalize_gbar(tail, kpi_identity(modulus, n - 1))
    return normalize_gbar(vcat([head], items))
end

"""
    cocycle_gbar_head(modulus, n, dimension, c) -> AbstractSimplex

The first item of `cocycle_gbar(modulus, n, dimension, c)`: the simplex of dimension `dimension - 1` of ``K(\\pi, n - 1)`` that is the twisting value; ``n \\ge 2``.
"""
function cocycle_gbar_head(modulus::Integer, n::Integer, dimension::Integer, c::Vector{Tuple{Int,Int}})
    n >= 2 || throw(ArgumentError("cocycle_gbar_head: n = $n should be at least 2"))
    c = Tuple{Int,Int}[(k, reduce_value(modulus, v)) for (k, v) in c]
    if n == dimension
        v = c[1][2]
        H = typeof(kpi_identity(modulus, n - 1))
        return v == 0 ? AbstractSimplex{H}(mask(dimension - 1), kpi_identity(modulus, n - 1)) : AbstractSimplex{H}(0, fundamental_geometric_simplex(modulus, dimension - 1, v))
    end
    _, c2 = split_cocycle(modulus, c)
    return cocycle_gbar(modulus, n - 1, dimension - 1, c2)
end

"""
    whitehead_simplex_rule(B, n, phi; modulus = 0) -> Function

`(d, g) -> AbstractSimplex`: ``\\tau`` of the nondegenerate generator `g` of dimension ``d \\ge 1`` of `B`, an `AbstractSimplex` of dimension `d - 1` of ``K(\\pi, n - 1)``, ``n \\ge 2``; `phi(g)`
is the integer value of the n-cochain on the nondegenerate n-simplex `g`. `modulus = 0` is K(Z, n - 1), 2 is ``K(\\mathbb{Z}/2, n - 1), m \\ge 3`` is ``K(\\mathbb{Z}/m, n - 1)``.
`phi` must be a normalized cocycle (mod `modulus`) of `B`: the function satisfies the identities of a twisting function only then.
"""
function whitehead_simplex_rule(B::SimplicialSet{G}, n::Integer, phi::Function; modulus::Integer = 0) where {G}
    n >= 2 || throw(ArgumentError("whitehead_simplex_rule: n = $n should be at least 2"))
    (modulus == 0 || modulus >= 2) || throw(ArgumentError("whitehead_simplex_rule: modulus $modulus"))
    identity = kpi_identity(modulus, n - 1)
    H = typeof(identity)
    return function (d::Integer, g::G)
        d = Int(d)
        d < n && return AbstractSimplex{H}(mask(d - 1), identity)
        return cocycle_gbar_head(modulus, n, d, geometric_simplex_cocycle(B, n, d, g, phi))
    end
end

"""
    twisting_simplex_rule_formula(B, chi; modulus = 0) -> Function

The twisting function of a 2-cocycle written out as a formula (the n = 2 case of `cocycle_gbar_head`): for a nondegenerate d-simplex sigma of ``B, d \\ge 2``, ``\\tau(\\sigma)`` is the bar [``g_{1}``|..|g_(d-1)] with
`g_p = chi(sigma[p-1, p, d]) - chi(sigma[p-1, p, d-1])`, sigma[a, b, c] the 2-face on the vertices a < b < c (0 if degenerate or if two vertices
coincide); mod 2 for `modulus = 2`. Kept as the reference that `whitehead_simplex_rule` at n = 2 is tested against (`twisting_simplex_rule` is that case).

**Method.** `cocycle_gbar_head` at n = 2, written out as a formula in the 2-faces.
"""
function twisting_simplex_rule_formula(B::SimplicialSet{G}, chi::Function; modulus::Integer = 0) where {G}
    modulus in (0, 2) || throw(ArgumentError("twisting_simplex_rule: modulus $modulus: only Z (0) and Z/2 (2) are ported"))
    # chi' on the 2-face of `g` (dimension d) spanned by the vertices a < b < c, 0 if it is degenerate or two vertices coincide
    function chip(g::G, d::Int, a::Int, b::Int, c::Int)
        (a < b < c) || return 0
        f = AbstractSimplex{G}(0, g); dim = d
        for i in d:-1:0
            (i == a || i == b || i == c) && continue
            f = face(B, i, f, dim); dim -= 1
        end
        f.degeneracy == 0 || return 0
        return Int(chi(f.geometric_simplex))
    end
    return function (d::Integer, g::G)
        d = Int(d)
        d >= 2 || return modulus == 0 ? AbstractSimplex{EMZ1Generator}(0, Int[]) : AbstractSimplex{Int}(0, 0)
        digits = Int[Base.checked_sub(chip(g, d, p - 1, p, d), chip(g, d, p - 1, p, d - 1)) for p in 1:d - 1]
        modulus == 2 && (digits = Int[mod(x, 2) for x in digits])
        return modulus == 0 ? z_bar_abstract_simplex(digits) : z2_bar_abstract_simplex(digits)
    end
end

"""
    twisting_simplex_rule(B, chi; modulus = 0) -> Function

`whitehead_simplex_rule(B, 2, chi; modulus)`: ``\\tau`` into ``K(\\pi, 1)`` of a 2-cochain ``\\chi`` (the integer value on a nondegenerate 2-simplex).
"""
twisting_simplex_rule(B::SimplicialSet, chi::Function; modulus::Integer = 0) = whitehead_simplex_rule(B, 2, chi; modulus)

"""
    cocycle_twisting(B, chi; modulus = 0) -> (Fibration, EMSpace)

The fibration ``B \\to K(\\pi, 1)`` (``\\pi = \\mathbb{Z}``, ``\\mathbb{Z}/2`` or `Z/modulus`) with the twisting function of `twisting_simplex_rule`, and the space ``K(\\pi, 1)``.
"""
function cocycle_twisting(B::SimplicialSet{G}, chi::Function; modulus::Integer = 0) where {G}
    K1 = modulus == 0 ? k_z_1() : modulus == 2 ? k_z2_1() : k_zp_1(modulus)
    return fibration(B, K1.group, twisting_simplex_rule(B, chi; modulus); name = "twisting($(B.name),$(K1.name))"), K1
end
