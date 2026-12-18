# SPDX-License-Identifier: GPL-3.0-or-later
# The constructions of spaces: wedge, cofiber (mapping cone), pushout, quotient by a subcomplex, skeleta, products and suspension, each a
# `Space` with its effective homology built from those of the pieces. Nothing is computed twice: the simplicial sets and equivalences are those of
# Pushouts.jl, CartesianProducts.jl and EilenbergZilber.jl, Suspensions.jl; this file wraps them and carries the chain complexes, so that
# the left bottom of every equivalence is the chain complex object of its space.
#
# The wedge, the cofiber and the pushout are pointed: the double mapping cylinder of the pushout (two vertices joined by the edge * x Delta^1)
# with that edge collapsed (`pointed_pushout`, homotopy equivalent; it has one vertex, so the Whitehead tower and the suspension apply).
# The quotient X/A is the strict collapse of A (default) or the cofiber of the inclusion.

as_space(S::Space) = S
as_space(X::SimplicialSet) = Space(X)


"`:trivial`, `:nontrivial` or `:unknown` for a free product or a product of groups whose statuses are given (van Kampen: Hatcher, Section 1.2)."
function pi1_combine(a::Symbol, b::Symbol)
    (a === :nontrivial || b === :nontrivial) && return :nontrivial
    (a === :trivial && b === :trivial) && return :trivial
    return :unknown
end

"Whether the space is connected: ``H_{0} = \\mathbb{Z}`` of its finite chain complex; a space with one vertex is; `nothing` if it cannot be told here."
function is_connected(S::Space)
    X = S.set
    is_effective(X) || return nothing
    length(X.basis(0)) == 1 && return true
    return homology_group(S.chains, 0) == AbelianGroup(1, Int[])
end

"``\\pi_{1}`` of the result of attaching the cone on `X` to `Y` along a map (cofiber, quotient): trivial when ``Y`` is simply connected and ``X`` connected (van Kampen)."
cone_pi1(X::Space, Y::Space) = () -> (pi1_status(Y) === :trivial && is_connected(X) === true) ? :trivial : :unknown

"""
    truncate_to(X, top) -> SimplicialSet

The same simplicial set with no nondegenerate simplex above dimension `top` (which must hold for `X`): the basis of a pushout or a product is
enumerated from those of its pieces, which costs more and more with the dimension, so `top_dimension` and the chain complexes ask it only up
to `top`. Faces, order, base point, boundary are those of `X`.
"""
function truncate_to(X::SimplicialSet{G}, top::Integer) where {G}
    is_effective(X) || return X
    b = X.basis
    return SimplicialSet{G}(X.name, n -> n > top ? G[] : b(n), X.lt, X.base_point, X.face, X.boundary, X.maxdeg, X.info)
end
top_dimension_of(S::Space) = is_finite(S) ? top_dimension(S.set) : nothing

"The point as a space."
point_space() = Space(point_simplicial_set(); name = "*", recipe = Any["point"], pi1 = :trivial)

function check_pointed(f::SimplicialMorphism{G,H}) where {G,H}
    (f.source.base_point === nothing || f.target.base_point === nothing) && throw(ArgumentError("$(f.name): the source and the target need base points"))
    f.simplex_rule(0, f.source.base_point)::AbstractSimplex{H} == AbstractSimplex{H}(0, f.target.base_point) ||
        throw(ArgumentError("$(f.name): the map does not send the base point of $(f.source.name) to that of $(f.target.name) (a pointed map is needed)"))
    return f
end

"""
    pointed_pushout(f, g, SX, SY, SZ; name, recipe, pi1) -> Space

The pointed pushout of ``f: X \\to Y`` and ``g: X \\to \\mathbb{Z}`` (the sets of the spaces `SX`, `SY`, `SZ`) with its effective homology from those of the three
spaces (`pointed_pushout_equivalence`, built when first asked for).
"""
function pointed_pushout(f::SimplicialMorphism, g::SimplicialMorphism, SX::Space, SY::Space, SZ::Space; name::AbstractString, recipe::AbstractVector, pi1)
    (f.source === SX.set && g.source === SX.set && f.target === SY.set && g.target === SZ.set) ||
        throw(ArgumentError("pointed_pushout: the maps are not between the sets of the given spaces"))
    check_pointed(f); check_pointed(g)
    P = simplicial_pushout(f, g; name = name)
    Q = simplicial_pointed_pushout(f, g; P, name = name)
    tops = (top_dimension_of(SX), top_dimension_of(SY), top_dimension_of(SZ))
    any(isnothing, tops) || (Q = truncate_to(Q, max(tops[1] + 1, tops[2], tops[3])))     # the cylinder X x Delta^1 adds one dimension
    CQ = simplicial_set_chain_complex(Q)
    effective_equivalence = () -> first(pointed_pushout_equivalence(f, g, effective_homology(SX), effective_homology(SY), effective_homology(SZ); P, Q, CQ))
    return Space(Q; name, recipe, pi1, chains = CQ, effective_equivalence, structural = true)
end

"""
    wedge(X, Y) -> Space
    X ∨ Y

The wedge of two pointed spaces (simplicial sets or spaces): the pointed pushout of `X <- * -> Y`, one vertex when `X` and `Y` have one. Its effective
homology is built from those of `X` and `Y`.

The connecting edge of the double mapping cylinder is collapsed (`pointed_pushout`), so the wedge has one vertex.
"""
function wedge(A, B)
    SA, SB = as_space(A), as_space(B)
    u, f, g = wedge_morphisms(SA.set, SB.set)
    Su = Space(u; name = "*", recipe = Any["point"], pi1 = :trivial)
    return pointed_pushout(f, g, Su, SA, SB; name = "$(SA.name) ∨ $(SB.name)", recipe = Any["wedge", SA.recipe, SB.recipe],
                                 pi1 = () -> pi1_combine(pi1_status(SA), pi1_status(SB)))
end
"""
    A ∨ B

The wedge sum of two pointed spaces, the same as `wedge(A, B)`.

**Method.** The pushout of the two base points.

**Reference.** Hatcher, Algebraic Topology, Chapter 0.
"""
∨(A::Union{Space,SimplicialSet}, B::Union{Space,SimplicialSet}) = wedge(A, B)

"""
    wedge(X...) -> Space

The wedge of one or more pointed spaces (or simplicial sets), built as a balanced tree of two-fold wedges: the first `k ÷ 2` factors are wedged
together, then the rest, then the two halves. `wedge(X)` is `X` as a space and `wedge(X, Y)` is `X ∨ Y`.

The tree is balanced because the type of a constructed space records how it was built. A left fold of k factors has a type of depth k, and its
compile time grows steeply with k (a left fold of 62 two-spheres did not compile in 14 minutes); the balanced tree has depth ⌈log2 k⌉.

**Example**
```julia
W = wedge(fill(Space(sphere(2)), 4)...)   # S^2 ∨ S^2 ∨ S^2 ∨ S^2
```
"""
wedge(X) = as_space(X)
wedge(Xs...) = balanced_tree(wedge, Any[Xs...])

"""
    product(X...) -> Space

The Cartesian product of one or more spaces (or simplicial sets), built as a balanced tree of two-fold products (`×`), for the same reason as
[`wedge`](@ref): the type of a constructed space records how it was built, so a left fold of k factors has a type of depth k.

**Example**
```julia
P = product(Space(sphere(2)), Space(sphere(2)), Space(sphere(3)))
```
"""
product(X) = as_space(X)
product(Xs...) = balanced_tree(product, Any[Xs...])

# op applied over xs as a balanced binary tree: the first length ÷ 2 elements, then the rest (the vector is untyped, so each two-fold
# construction is compiled for its own pair of types only)
function balanced_tree(op, xs::Vector{Any})
    isempty(xs) && throw(ArgumentError("$(op === wedge ? "wedge" : "product"): at least one factor is needed"))
    length(xs) == 1 && return as_space(xs[1])
    h = length(xs) ÷ 2
    return op(balanced_tree(op, xs[1:h]), balanced_tree(op, xs[h+1:end]))
end

"""
    cofiber(f; name) -> Space
    mapping_cone(f; name) -> Space

The cofiber (reduced mapping cone) `Cf = Y ∪_f CX` of a pointed simplicial map ``f: X \\to Y`` (a `SpaceMap` from `simplicial_map`, or a
`SimplicialMorphism`): the pointed pushout of `Y <- X -> *`. Its effective homology is built from those of `X` and `Y`.

**Method.** The mapping cone as the pushout of ``Y \\leftarrow X \\to *``, with the connecting edge of the double mapping cylinder collapsed (`pointed_pushout`).

**Reference.** Hatcher, Algebraic Topology, Section 0 ("mapping cone").
"""
function cofiber(m::SpaceMap; name::AbstractString = "C($(m.f.name))")
    X, Y = m.source, m.target
    u = point_simplicial_set()
    G = typeof(X.set.base_point)
    g = SimplicialMorphism{G,Int32}("const", X.set, u, (k, x) -> AbstractSimplex{Int32}(mask(k), Int32(1)))
    Su = Space(u; name = "*", recipe = Any["point"], pi1 = :trivial)
    return pointed_pushout(m.f, g, X, Y, Su; name, recipe = Any["cofiber", m.f.name, X.recipe, Y.recipe], pi1 = cone_pi1(X, Y))
end
cofiber(f::SimplicialMorphism; kw...) = cofiber(SpaceMap(as_space(f.source), as_space(f.target), f); kw...)
const mapping_cone = cofiber

"""
    pushout(f, g; name) -> Space

The pointed pushout of ``f: X \\to Y`` and ``g: X \\to \\mathbb{Z}`` (`SpaceMap`s with the same source space), with its effective homology from those of `X`, `Y`, `Z`.

The double mapping cylinder of `f` and `g` with its connecting edge `* x Delta^1` collapsed (`pointed_pushout`).
"""
function pushout(f::SpaceMap, g::SpaceMap; name::AbstractString = "simplicial_pushout($(f.f.name), $(g.f.name))")
    f.source === g.source || throw(ArgumentError("pushout: the two maps must have the same source space"))
    X, Y, Z = f.source, f.target, g.target
    pi1 = () -> (pi1_status(Y) === :trivial && pi1_status(Z) === :trivial && is_connected(X) === true) ? :trivial : :unknown
    return pointed_pushout(f.f, g.f, X, Y, Z; name, recipe = Any["pushout", f.f.name, g.f.name, X.recipe, Y.recipe, Z.recipe], pi1)
end

# ---- skeleta and quotients ----

"""
    skeleton(X, k) -> Space

The `k`-skeleton of a finite simplicial set or space: every nondegenerate simplex of dimension at most `k`, with the same faces (and explicit
boundary, if any). `skeleton_inclusion(X, k)` is its inclusion into `X`, as a `SpaceMap`.

**Method.** The ``k``-skeleton of a simplicial set: the simplicial subset generated by the nondegenerate simplices of dimension at most ``k``.

**Reference.** May, Simplicial Objects in Algebraic Topology (the n-skeleton of a simplicial set).
"""
skeleton(A, k::Integer) = skeleton_inclusion(A, k).source

"""
    skeleton_inclusion(A, k) -> SimplicialMap

The inclusion of the ``k``-skeleton of `A` (the simplicial subset generated by the nondegenerate simplices of dimension at most ``k``) into `A`; `skeleton(A, k)` is its source.

**Method.** The simplicial subset generated by the simplices of dimension at most ``k``.

**Reference.** May, Simplicial Objects in Algebraic Topology, Section 1.
"""
function skeleton_inclusion(A, k::Integer)
    SA = as_space(A)
    X = SA.set
    is_effective(X) || throw(ArgumentError("skeleton: $(SA.name) is not finite"))
    k >= 0 || throw(ArgumentError("skeleton: k = $k < 0"))
    G = typeof(X.base_point)
    sk = simplicial_set(G; face = X.face, basis = d -> d <= k ? X.basis(d) : G[], lt = X.lt, base_point = X.base_point, boundary = X.boundary,
                        name = "sk_$k($(X.name))", info = X.info)
    pi1 = k >= 2 ? (() -> pi1_status(SA)) : one_skeleton_pi1(sk)
    S = Space(sk; name = "sk_$k($(SA.name))", recipe = Any["skeleton", SA.recipe, Int(k)], pi1)
    return SpaceMap(S, SA, SimplicialMorphism{G,G}("incl", sk, X, (m, g) -> AbstractSimplex{G}(0, g)))
end

"""
    quotient(incl; route = :collapse, name) -> Space

The quotient `X/A` of a finite simplicial set by a simplicial subset, given by its inclusion `incl: A -> X` (a `SpaceMap` as `skeleton_inclusion`
returns, or a `SimplicialMorphism` that sends every generator to itself, as `geometric_simplices_simplicial_subset` returns).
- `route = :collapse`: the simplices of `X` not in `A`, a face in `A` becoming the base point (degenerate). `A` must contain every vertex of `X`, so
  that the quotient has one vertex. Its effective homology is that of the finite complex.
- `route = :cofiber`: the cofiber of the inclusion, `X ∪ CA`, with the effective homology built from those of `A` and `X`.
The two are homotopy equivalent (Hatcher, Algebraic Topology, Proposition 0.17: `X ∪ CA ≃ X/A` for a CW pair).

**Method.** The quotient of a simplicial set by a simplicial subset, collapsed to the base point.

**Reference.** Hatcher, Algebraic Topology, Proposition 0.17 (the equivalence with the cofiber).
"""
function quotient(m::SpaceMap; route::Symbol = :collapse, name::AbstractString = "$(m.target.name)/$(m.source.name)")
    route in (:collapse, :cofiber) || throw(ArgumentError("quotient: route $(repr(route)) is not :collapse or :cofiber"))
    A, X = m.source.set, m.target.set
    (is_effective(A) && is_effective(X)) || throw(ArgumentError("quotient: $(m.target.name) and $(m.source.name) must be finite"))
    G = typeof(X.base_point)
    typeof(A.base_point) === G || throw(ArgumentError("quotient: the map is not an inclusion (the generators of the two sets differ in type)"))
    topA = top_dimension(A)
    inA = [Set{G}(A.basis(d)) for d in 0:topA]
    for d in 0:topA, g in A.basis(d)
        (m.f.simplex_rule(d, g) == AbstractSimplex{G}(0, g) && g in X.basis(d)) || throw(ArgumentError("quotient: the map is not an inclusion (at the generator $g of dimension $d)"))
    end
    route === :cofiber && return cofiber(m; name)
    collect(X.basis(0)) ⊆ inA[1] || throw(ArgumentError("quotient: $(m.source.name) does not contain every vertex of $(m.target.name), so X/A would have several vertices; use route = :cofiber"))
    isin(g, d) = 0 <= d <= topA && g in inA[d + 1]
    base = X.base_point
    basis = d -> d == 0 ? G[base] : G[g for g in X.basis(d) if !isin(g, d)]
    face_fn = function (i, k, g)
        a = X.face(i, k, g)::AbstractSimplex{G}
        isin(a.geometric_simplex, k - 1 - count_ones(a.degeneracy)) && return AbstractSimplex{G}(mask(k - 1), base)
        return a
    end
    boundary = X.boundary === nothing ? nothing : ((n, g) -> [t for t in X.boundary(n, g) if !isin(t[1], n - 1)])
    Q = simplicial_set(G; face = face_fn, basis = basis, lt = X.lt, base_point = base, boundary = boundary, name = name)
    return Space(Q; name, recipe = Any["quotient", m.target.recipe, m.source.recipe], pi1 = cone_pi1(m.source, m.target))
end
quotient(f::SimplicialMorphism; kw...) = quotient(SpaceMap(as_space(f.source), as_space(f.target), f); kw...)

# ---- products and suspensions ----

"""
    product(X, Y) -> Space
    X × Y

The Cartesian product of two spaces (or simplicial sets), with the effective homology of Eilenberg-Zilber from those of the factors.

**Method.** The Eilenberg-Zilber reduction of the chain complex of the product to the tensor product of those of the factors (`cartesian_product_effective_homology`).
"""
function product(A, B)
    SA, SB = as_space(A), as_space(B)
    fin = is_finite(SA) && is_finite(SB)
    P = cartesian_product(SA.set, SB.set; effective = fin)
    fin && (P = truncate_to(P, top_dimension_of(SA) + top_dimension_of(SB)))
    pc = ProductComplexes{typeof(SA.set.base_point),typeof(SB.set.base_point)}(SA.set, SB.set, SA.chains, SB.chains, P, simplicial_set_chain_complex(P), tensor_product(SA.chains, SB.chains))
    effective_equivalence = () -> cartesian_product_effective_homology(pc, effective_homology(SA), effective_homology(SB))
    return Space(pc.P; name = "$(SA.name) × $(SB.name)", recipe = Any["product", SA.recipe, SB.recipe], chains = pc.CP, effective_equivalence, structural = true,
                 pi1 = () -> pi1_combine(pi1_status(SA), pi1_status(SB)))
end
LinearAlgebra.cross(A::Union{Space,SimplicialSet}, B::Union{Space,SimplicialSet}) = product(A, B)

"""
    suspension(S::Space) -> Space

The reduced suspension of a space with one vertex, with the suspension of its effective homology (the chain complex of the suspended set is the
suspension of the chain complex of the set). A suspension is simply connected.

**Method.** The suspension of the effective homology of `S` (`suspension_equivalence`). When the top complex of the equivalence of `S` has generators below degree 0 (the bicone of a pushout), a finite suspension uses the minimal reduction of its own chain complex, and an infinite one is refused (the suspension of a basis with negative degrees is not taken).
"""
function suspension(S::Space; name::AbstractString = "Σ$(S.name)")
    SX = suspension(S.set)
    C = simplicial_set_chain_complex(SX)
    effective_equivalence = function ()
        E = effective_homology(S)
        if E.top_complex.graded_module.mindeg < 0
            # the top of the equivalence of a pushout is a bicone, with generators below degree 0, which the suspension of complexes refuses:
            # a finite suspension takes the minimal reduction of its own complex instead
            is_effective(SX) && return minimal_effective_homology(SX, C)
            throw(ArgumentError("suspension: the effective homology of $(S.name) has a top complex with generators below degree 0 (a bicone, from a pushout), " *
                                "which cannot be suspended, and $(S.name) is not finite; suspend the pieces before the pushout"))
        end
        return E.left_complex === E.top_complex ? suspension_equivalence(E; top_complex = C) : suspension_equivalence(E; left_complex = C)
    end
    return Space(SX; name, recipe = Any["suspension", S.recipe], chains = C, effective_equivalence, structural = true, pi1 = :trivial)
end
