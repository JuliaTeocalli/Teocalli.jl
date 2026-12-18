# SPDX-License-Identifier: GPL-3.0-or-later
# Builtin simplicial sets: spheres, Moore spaces, the standard simplices, real projective spaces, wedges of spheres and simplicial subsets.
# Method: each set is given by its nondegenerate simplices and their faces, with an explicit boundary where it is known in closed form.
#
# `sphere(n)`: generators * (dimension 0) and S_n (dimension n), every face of S_n is the base point fully degenerated, d = 0.
# `moore(p, n)`: generators * , M_n (dimension n) and N_{n+1} (dimension n + 1), faces of M_n are the degenerate base point, faces d_i of
# N_{n+1} are M_n for even i < 2p and the degenerate base point otherwise, and the boundary is d N_{n+1} = p M_n (given explicitly).
# `delta(n)`: the simplices are the non-empty subsets of {0..n} as bitmasks (Int), d_i clears the i-th set bit
# from the low end, base_point = 1; `delta_infinity()` has every bitmask and no list of simplices (locally effective).
#
# The generators are Int32 (sphere, Moore: always 1, the dimension tells which cell) or Int (delta); `moore` throws
# `ArgumentError` when n + 1 < 2p - 2. There the faces give d N_{n+1} = c M_n with c = min(floor((n+1)/2) + 1, p) < p
# while the explicit boundary is p M_n: the simplicial set and its chain complex would disagree (for p = 5, n = 2 the simplicial set
# of M(Z/2, 2) with the chain complex of M(Z/5, 2)). `moore_space` builds M(Z/p, n) in that range by suspension.

"""
    sphere(n) -> SimplicialSet{Int32}

The sphere ``S^{n}``, ``n \\ge 1``: the base point and one nondegenerate `n`-simplex whose faces are all the base point.
"""
function sphere(n::Integer)
    n >= 1 || throw(ArgumentError("sphere: the dimension $n should be positive"))
    basis = d -> d == 0 || d == n ? Int32[1] : Int32[]
    return simplicial_set(Int32; face = (i, m, g) -> AbstractSimplex{Int32}(mask(n - 1), Int32(1)), basis = basis, base_point = Int32(1),
                          boundary = (m, g) -> Tuple{Int32,Int}[], name = "S^$n")
end

"""
    moore(p, n) -> SimplicialSet{Int32}

The Moore space ``M(\\mathbb{Z}/p, n)`` with three nondegenerate simplices (see the header). Throws `ArgumentError` when `n + 1 < 2p - 2`, where the
faces and the boundary of this model disagree.
"""
function moore(p::Integer, n::Integer)
    p >= 1 || throw(ArgumentError("moore: p = $p < 1"))
    n >= 1 || throw(ArgumentError("moore: n = $n < 1"))
    n + 1 >= 2p - 2 || throw(ArgumentError("moore: the three-simplex model is inconsistent for n + 1 < 2p - 2 (its faces give the boundary " *
                                           "$(min((n + 1) ÷ 2 + 1, p)) M, its chain complex $p M); use n >= $(2p - 3)"))
    basis = d -> d == 0 || d == n || d == n + 1 ? Int32[1] : Int32[]
    face = function (i, m, g)
        m == n && return AbstractSimplex{Int32}(mask(n - 1), Int32(1))
        (isodd(i) || i >= 2p) && return AbstractSimplex{Int32}(mask(n), Int32(1))
        return AbstractSimplex{Int32}(0, Int32(1))
    end
    boundary = (m, g) -> m == n + 1 ? Tuple{Int32,Int}[(Int32(1), Int(p))] : Tuple{Int32,Int}[]
    return simplicial_set(Int32; face = face, basis = basis, base_point = Int32(1), boundary = boundary, name = "M(Z/$p,$n)")
end

# d_i of a bitmask simplex: clear the i-th set bit counted from the low end
function delta_face(i::Integer, m::Integer, g::Int)
    bmark = Int(i); pmark = 1; g2 = g
    while true
        if isodd(g2)
            bmark -= 1
            bmark < 0 && return AbstractSimplex{Int}(0, xor(g, pmark))
        end
        pmark <<= 1; g2 >>= 1
    end
end

# the boundary of a bitmask simplex: sum over the set bits from the low end with alternating signs, starting at +
function delta_boundary(m::Integer, g::Int)
    m == 0 && return Tuple{Int,Int}[]
    ts = Tuple{Int,Int}[]; sign = 1; g2 = g; pmark = 1
    while g2 != 0
        if isodd(g2)
            push!(ts, (xor(g, pmark), sign)); sign = -sign
        end
        g2 >>= 1; pmark <<= 1
    end
    return ts
end

"""
    delta(n) -> SimplicialSet{Int}

The standard `n`-simplex: its faces as bitmasks, in increasing order.
"""
function delta(n::Integer)
    n >= 0 || throw(ArgumentError("delta: n = $n < 0"))
    basis = function (d)
        (d < 0 || d > n) && return Int[]
        return Int[g for g in 1:(1 << (n + 1)) - 1 if count_ones(g) == d + 1]
    end
    return simplicial_set(Int; face = delta_face, basis = basis, base_point = 1, boundary = delta_boundary, name = "Delta($n)")
end

"""
    delta_infinity() -> SimplicialSet{Int}

Every non-empty finite set of vertices `0, 1, 2, ...` (as a bitmask), locally effective.
"""
delta_infinity() = simplicial_set(Int; face = delta_face, basis = nothing, base_point = 1, boundary = delta_boundary, name = "Delta(infinity)")

"""
    real_projective_bar_model(k = 1, l = nothing) -> SimplicialSet{Int}

The simplicial set with one nondegenerate simplex ``e_{d}`` in each dimension `d` with `d = 0` or ``k \\le d < l`` (`l = nothing`: no
upper bound), the generator being the dimension `d` itself; base point 0. Faces: for ``d \\le k`` the degenerate base point, otherwise
``d_{0} = d_{d} = e_{d-1}``, ``d_{k+1}``'s interior faces the degenerate base point (`d = k + 1`) and `d_i = s_{i-1} e_{d-2}` (`0 < i < d`).
The boundary is `d e_d = 2 e_{d-1}` for even `d > k` and 0 otherwise (given explicitly). `real_projective_bar_model()`
(`k = 1`, `l = nothing`) is ``\\mathbb{RP}^{\\infty}``, the underlying simplicial set of ``K(\\mathbb{Z}/2, 1)``. The generators are ordered by dimension.
The two integer arguments are not accepted in either order: ``k \\le l`` is required.
"""
function real_projective_bar_model(k::Integer = 1, l::Union{Nothing,Integer} = nothing)
    k >= 1 || throw(ArgumentError("real_projective_bar_model: k = $k should be positive"))
    l === nothing || l >= k || throw(ArgumentError("real_projective_bar_model: k = $k > l = $l"))
    top = l === nothing ? typemax(Int) : Int(l)
    basis = d -> (d < 0 || 0 < d < k || d >= top) ? Int[] : Int[d]
    face = function (i, m, g)
        m <= k && return AbstractSimplex{Int}(mask(m - 1), 0)
        (i == 0 || i == m) && return AbstractSimplex{Int}(0, m - 1)
        m == k + 1 && return AbstractSimplex{Int}(mask(m - 1), 0)
        return AbstractSimplex{Int}(1 << (i - 1), m - 2)
    end
    boundary = (m, g) -> (m <= k || isodd(m)) ? Tuple{Int,Int}[] : Tuple{Int,Int}[(m - 1, 2)]
    return simplicial_set(Int; face = face, basis = basis, base_point = 0, boundary = boundary, name = l === nothing ? "RP^inf($k)" : "RP($k,$l)")
end

"""
    sphere_wedge(dims...) -> SimplicialSet{Int32}

The wedge of spheres `S^{d_1} v S^{d_2} v ...` (``d_{i} \\ge 1``): one vertex and, for each ``d_{i}``, one nondegenerate simplex of dimension ``d_{i}`` whose faces
are all the base point, with zero boundary. The generators of dimension `d` are `1 .. count(d_i == d)` in the order of `dims`, the vertex is `1`.
The generators are `Int32` indices, not named symbols.
"""
function sphere_wedge(dims::Integer...)
    all(d -> d >= 1, dims) || throw(ArgumentError("sphere_wedge: dimensions must be at least 1, got $dims"))
    counts = Dict{Int,Int}(); for d in dims; counts[d] = get(counts, d, 0) + 1; end
    basis = n -> n == 0 ? Int32[1] : Int32.(1:get(counts, n, 0))
    face = (i, m, g) -> AbstractSimplex{Int32}(mask(m - 1), Int32(1))
    boundary = (m, g) -> Tuple{Int32,Int}[]
    return simplicial_set(Int32; face = face, basis = basis, base_point = Int32(1), boundary = boundary, name = "S" * join(dims, "v"))
end

"""
    geometric_simplices_simplicial_subset(X, n, gens; name) -> (SimplicialSet, SimplicialMorphism)

The simplicial subset of `X` generated by the nondegenerate simplices `gens` of dimension `n` (their faces, and the base point), and the inclusion.
`gens` may also be a combination `c` of the chain complex `C` of `X`: `geometric_simplices_simplicial_subset(X, C, c)`, the simplices of its terms.
"""
function geometric_simplices_simplicial_subset(X::SimplicialSet{G}, n::Integer, gens::AbstractVector; name::AbstractString = "sub($(X.name))") where {G}
    is_effective(X) || throw(ArgumentError("geometric_simplices_simplicial_subset: $(X.name) is not effective"))
    levels = [Set{G}() for _ in 0:n]
    union!(levels[n + 1], G[g for g in gens])
    for d in n:-1:1, g in collect(levels[d + 1]), i in 0:d
        f = X.face(i, d, g)::AbstractSimplex{G}
        push!(levels[d - count_ones(f.degeneracy)], f.geometric_simplex)        # d - 1 - logcount(degeneracy) + 1 (levels is 1-based)
    end
    X.base_point === nothing || push!(levels[1], X.base_point)
    sets = [sort!(collect(G, l); lt = X.lt) for l in levels]
    basis = k -> 0 <= k <= n ? sets[k + 1] : G[]
    sub = simplicial_set(G; face = X.face, basis = basis, lt = X.lt, base_point = X.base_point, boundary = X.boundary, name = name, info = X.info)
    incl = SimplicialMorphism{G,G}("incl", sub, X, (m, g) -> AbstractSimplex{G}(0, g))
    return sub, incl
end
geometric_simplices_simplicial_subset(X::SimplicialSet, C::ChainComplex, c::Combination; kw...) = geometric_simplices_simplicial_subset(X, c.degree, [g for (g, _) in generator_terms(C, c)]; kw...)
