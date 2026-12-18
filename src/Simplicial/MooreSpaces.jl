# SPDX-License-Identifier: GPL-3.0-or-later
# Moore spaces M(Z/p, n) for every p >= 2 and n >= 1, and a re-indexing of finite simplicial sets.
# Method: disk-pasting of M(Z/p, 1) and iterated reduced suspension; ref: Hatcher, Algebraic Topology, Example 2.40 (the Moore space as the cofibre of the degree p map of
# spheres).
#
# The three-simplex model `moore` has the base point, `M_n` and `N_{n+1}`; its faces would give `d N_{n+1} = c M_n` with
# c = min(floor((n + 1)/2) + 1, p), not p, when n + 1 < 2p - 2 (a single simplex of dimension n + 1 has only n + 2 faces, so it cannot hit M_n p times); `moore` refuses
# that range. M1(p) = S^1 cup_p e^2 here has the base point, p 1-simplices M = a_1, a_2, ..., a_p and p 2-simplices: tau_k (k < p) with faces (d_0, d_1, d_2) =
# (a_k, a_{k+1}, M) and omega with faces (a_p, *, *); d tau_k = a_k - a_{k+1} + M, d omega = a_p, so a_k = k M and p M = 0: H_1 = Z/p, H_2 = 0 (the boundary matrix is square of
# determinant +- p). M(Z/p, n) = Sigma^{n-1} M1(p) for n >= 2 (a suspension of a Moore space is a Moore space, homology shifts).
# `moore_space(p, n)` uses the three-simplex `moore` when it is consistent (n + 1 >= 2p - 2: three simplices), the suspension route otherwise, or the one asked for with `model`.
# The suspension route has p simplices in dimension n and p in dimension n + 1 (for n >= 2; M1(p) itself has p of dimension 1 and p of dimension 2).

"""
    reindex(X, top; name) -> SimplicialSet{Int32}

A finite simplicial set (effective, nondegenerate simplices up to dimension `top`) with its generators numbered `1..` within each dimension in the order of `X`; the
base point must be the first vertex. Same faces and homology (the boundary is the alternating sum of the faces: `X` must have no explicit boundary that differs).

**Method.** Relabelling of the generators to an `Int32` table, so that big suspensions use the `Int32` code paths of the rest of the package.
"""
function reindex(X::SimplicialSet{G}, top::Integer; name::AbstractString = X.name) where {G}
    is_effective(X) || throw(ArgumentError("reindex: $(X.name) is not effective"))
    gens = [sort!(collect(G, X.basis(d)); lt = X.lt) for d in 0:top]
    idx = [Dict{G,Int32}(g => Int32(i) for (i, g) in enumerate(gs)) for gs in gens]
    X.base_point !== nothing && get(idx[1], X.base_point, Int32(0)) == 1 || throw(ArgumentError("reindex: the base point of $(X.name) is not the first vertex"))
    faces = Vector{Vector{Vector{AbstractSimplex{Int32}}}}(undef, top + 1)
    faces[1] = Vector{Vector{AbstractSimplex{Int32}}}()
    for d in 1:top
        faces[d + 1] = [AbstractSimplex{Int32}[let f = X.face(i, d, g)::AbstractSimplex{G}
                                        AbstractSimplex{Int32}(f.degeneracy, idx[d - 1 - count_ones(f.degeneracy) + 1][f.geometric_simplex])
                                    end for i in 0:d] for g in gens[d + 1]]
    end
    return table_simplicial_set([length(g) for g in gens], faces; name = name)
end

"""
    moore1(p) -> SimplicialSet{Int32}

``M(\\mathbb{Z}/p, 1) = S^{1}`` cup_p ``e^{2}`` (the Moore space of the header) built by disk-pasting the 2-simplices `tau_1 .. tau_{p-1}`, `omega` onto the wedge of `p` circles.
"""
function moore1(p::Integer)
    p >= 1 || throw(ArgumentError("moore1: p = $p < 1"))
    X = finite_simplicial_set(["*"], [FiniteCell(i == 1 ? "M" : "a$i", 1, Tuple{Vector{Int},String}[]) for i in 1:p]; name = "wedge$p")
    for k in 1:p - 1
        X = disk_pasting(X, 2, Int32(1000 + k), [AbstractSimplex{Int32}(0, Int32(k)), AbstractSimplex{Int32}(0, Int32(k + 1)), AbstractSimplex{Int32}(0, Int32(1))]; name = "M1($p)")
    end
    return disk_pasting(X, 2, Int32(1000 + p), [AbstractSimplex{Int32}(0, Int32(p)), AbstractSimplex{Int32}(mask(1), Int32(1)), AbstractSimplex{Int32}(mask(1), Int32(1))]; name = "M(Z/$p,1)")
end

"""
    moore_space(p, n; model = :auto) -> SimplicialSet{Int32}

The Moore space `M(Z/p, n) = S^n cup_p e^{n+1}` for ``p \\ge 2``, ``n \\ge 1``, as a finite simplicial set with one vertex, `H~_n = Z/p`, no other reduced homology.
`model = :minimal` is `moore(p, n)` (one vertex, one `n`-simplex and one `(n+1)`-simplex; refused when `n + 1 < 2p - 2`), `:suspension` is ``\\Sigma^{n-1}`` of `moore1(p)` (`p` simplices of dimension `n`, `p` of dimension `n + 1`),
`:auto` (default) takes the minimal model where it is consistent and the suspension otherwise.

**Method.** Disk-pasting of ``M(\\mathbb{Z}/p,1)`` and iterated reduced suspension.

**Reference.** Hatcher, Algebraic Topology, Example 2.40.
"""
function moore_space(p::Integer, n::Integer; model::Symbol = :auto)
    p >= 2 || throw(ArgumentError("moore_space: p = $p < 2"))
    n >= 1 || throw(ArgumentError("moore_space: n = $n < 1"))
    model in (:auto, :minimal, :suspension) || throw(ArgumentError("moore_space: model $model is not :auto, :minimal or :suspension"))
    (model === :minimal || (model === :auto && n + 1 >= 2p - 2)) && return moore(p, n)
    X = moore1(p)
    for _ in 2:n
        X = suspension(X)
    end
    return reindex(X, n + 1; name = "M(Z/$p,$n)")
end
