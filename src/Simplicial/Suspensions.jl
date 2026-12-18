# SPDX-License-Identifier: GPL-3.0-or-later
# Suspension of simplicial sets, and the coalgebra of a simplicial set (its Alexander-Whitney diagonal).
# Method: the reduced suspension of a one-vertex simplicial set, with the suspension of its chain complex as boundary; the Alexander-Whitney
# diagonal on normalized chains.
#
# The reduced suspension of a simplicial set X with one vertex: (Sigma X)_0 = {s}, (Sigma X)_1 = {}, (Sigma X)_n = X_{n-1} for the nondegenerate
# simplices (n >= 2), d_n g = the base point (fully degenerate), d_i g = d_i^X g for i < n, a face of g that is the fully degenerate base point
# of X becoming the fully degenerate `s`. Its chain complex is the suspension of the chain complex of X (the
# boundary of `Sigma X` is the suspension of the boundary of X: `boundary` here, also when X has an explicit boundary).
#
# (1) A simplicial set with more than one vertex (effective ones are checked) is refused with an ArgumentError: the basis of Sigma X drops the
# whole of degree 0, so a second vertex would be lost and its faces would be wrong; (2) the coproduct of Sigma X is the suspension of the coproduct of X, and
# `suspension_coalgebra` gives it; `simplicial_set_coalgebra(Sigma X)` computes the Alexander-Whitney diagonal of the faces of Sigma X, which agrees with it
# (tested: the front faces of a simplex of Sigma X are degenerate except the vertex and the whole simplex, so the diagonal is primitive); (3) there are no
# registries.

"""
    suspension(X::SimplicialSet) -> SimplicialSet{Union{SBase,G}}

The reduced suspension of the simplicial set `X`, which must have one vertex (the base point).
"""
function suspension(X::SimplicialSet{G}; name::AbstractString = "S($(X.name))") where {G}
    SG = Union{SBase,G}
    X.base_point === nothing && throw(ArgumentError("suspension: $(X.name) has no base point"))
    if is_effective(X)
        nv = length(X.basis(0))
        nv == 1 || throw(ArgumentError("suspension: $(X.name) has $nv vertices; the reduced suspension is defined for one vertex (the suspension drops degree 0, so the faces would be wrong otherwise)"))
    end
    CX = simplicial_set_chain_complex(X)
    face_fn = function (i, m, g)
        m >= 2 || throw(ArgumentError("suspension: a simplex of dimension $m of a suspension has no faces below dimension 1 (the generator $g)"))
        i == m && return AbstractSimplex{SG}(mask(m - 1), S_BASE_GENERATOR)
        f = X.face(i, m - 1, g)::AbstractSimplex{G}
        f.degeneracy == mask(m - 2) && return AbstractSimplex{SG}(mask(m - 1), S_BASE_GENERATOR)
        return AbstractSimplex{SG}(f.degeneracy, f.geometric_simplex)
    end
    boundary = function (n, g)
        id = intern!(interner(CX, n - 1), g)
        c = differential_of_generator(CX, n - 1, id)
        if n == 2
            iszero(c) || throw(ArgumentError("suspension: the boundary of the 1-simplex $g of $(X.name) is not zero"))
            return Tuple{SG,Int}[]
        end
        return Tuple{SG,Int}[(h, k) for (h, k) in generator_terms(CX, c)]
    end
    basis = is_effective(X) ? (n -> n == 0 ? SG[S_BASE_GENERATOR] : n == 1 ? SG[] : SG[g for g in X.basis(n - 1)]) : nothing
    lt = (a, b) -> (a isa SBase || b isa SBase) ? false : X.lt(a, b)
    return simplicial_set(SG; face = face_fn, basis = basis, lt = lt, base_point = S_BASE_GENERATOR, boundary = boundary,
                          maxdeg = X.maxdeg >= NO_MAXDEG ? NO_MAXDEG : X.maxdeg + 1, name = name, info = X.info)
end

"""
    simplicial_set_coalgebra(X, C = simplicial_set_chain_complex(X)) -> Coalgebra

The chain complex `C` of `X` with the Alexander-Whitney diagonal: for a nondegenerate simplex `g` of dimension `n`
    `coproduct g = sum_{i = 0..n} (front i-face of g) (x) (back (n-i)-face of g)`, the front face `d_{i+1} ... d_n g` and the back face `d_0^i g`,
the terms with a degenerate factor dropped (normalized chains). In each term `left_dimension` is the dimension of the front face and
`right_dimension` that of the back face.
"""
function simplicial_set_coalgebra(X::SimplicialSet{G}, C::ChainComplex = simplicial_set_chain_complex(X); name::AbstractString = "AW($(X.name))") where {G}
    T = tensor_product(C, C)
    rule = function (n, id)
        g = generator(interner(C.graded_module, n), id)
        back = Vector{AbstractSimplex{G}}(undef, n + 1)         # back[k + 1] = d_0^k g, of dimension n - k
        a = AbstractSimplex{G}(0, g); back[1] = a
        for k in 1:n
            a = face(X, 0, a, n - k + 1)
            back[k + 1] = a
        end
        ts = Tuple{Int,Int,Int,Int}[]
        f = AbstractSimplex{G}(0, g)                              # the front face of dimension n - j
        for j in 0:n
            q = n - j
            b = back[q + 1]                            # d_0^{n-j} g: dimension j
            if f.degeneracy == 0 && b.degeneracy == 0
                push!(ts, (q, Int(intern!(interner(C.graded_module, q), f.geometric_simplex)), Int(intern!(interner(C.graded_module, j), b.geometric_simplex)), 1))
            end
            j < n && (f = face(X, q, f, q))
        end
        return tensor_combination(T, n, ts)
    end
    return coalgebra(C, rule; strategy = :generator, name = name, tensor = T)
end

"""
    suspension_simplicial_set_coalgebra(X) -> Coalgebra

The coalgebra of the suspension of `X`: the suspension of the Alexander-Whitney coalgebra of `X`, its complex being the
suspension of the chain complex of `X`.
"""
suspension_simplicial_set_coalgebra(X::SimplicialSet; name::AbstractString = "S($(X.name))") = suspension_coalgebra(simplicial_set_coalgebra(X); name = name)
