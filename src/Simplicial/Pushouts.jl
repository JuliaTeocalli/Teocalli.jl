# SPDX-License-Identifier: GPL-3.0-or-later
# Pushouts (double mapping cylinders) of simplicial sets, their effective homology, and the wedge, join and smash product they give.
# Method: the double mapping cylinder and its chain complex as a cone; the effective homology from the cone reduction.
#
# The pushout of `f: X -> Y` and `g: X -> Z` is the double mapping cylinder `Y u (X x Delta^1) u Z`: its simplices are those of Y (tag 1), of Z (tag 2) and the simplices of X x Delta^1 over the open edge
# (tag 0: the simplices of X x Delta^1 whose second coordinate is neither vertex of Delta^1); the faces of a tag-0 simplex that land on a cover go through f (cover 1) or g (cover 2) into Y or Z. The base point
# is that of Y; the base point of Z is a second vertex, joined to the first by the edge `* x Delta^1`: the pushout has two vertices (see `pointed_pushout`).
# The chain complex of the pushout is isomorphic to `cone2(chi)`, `chi = shift rho d sigma: rc(X) -> Sigma2(C(Y) + C(Z))`, which gives its effective homology from those of X, Y and Z.
# The isomorphism of the generators of `cone2(chi)` and of the pushout carries signs (see `pushout_equivalence`: without them it fails to commute with the differentials when d != 0 on Y, Z);
# a generator is `P0(c)`, `P1(y)` or `P2(z)` (wrappers of the generators of X x Delta^1, Y, Z); the equivalences of X, Y, Z are arguments; `pushout` requires the very same source
# `X` (the same object) for `f` and `g`; the empty-X pushout (a disjoint union) is not special-cased.

"Wrapper generators of a pushout: `P0` over the open edge of `X x Delta^1`, `P1` from Y, `P2` from Z."
struct P0{T}; old::T; end
struct P1{T}; old::T; end
struct P2{T}; old::T; end
Base.:(==)(a::P0, b::P0) = a.old == b.old
Base.:(==)(a::P1, b::P1) = a.old == b.old
Base.:(==)(a::P2, b::P2) = a.old == b.old
Base.hash(a::P0, h::UInt) = hash(a.old, hash(:P0, h))
Base.hash(a::P1, h::UInt) = hash(a.old, hash(:P1, h))
Base.hash(a::P2, h::UInt) = hash(a.old, hash(:P2, h))
const PushoutGenerator{A,B,C} = Union{P0{A},P1{B},P2{C}}
Base.show(io::IO, a::P0) = print(io, "P0(", a.old, ")")
Base.show(io::IO, a::P1) = print(io, "P1(", a.old, ")")
Base.show(io::IO, a::P2) = print(io, "P2(", a.old, ")")
ptag(a::P0) = 0
ptag(a::P1) = 1
ptag(a::P2) = 2

"""
    simplicial_pushout(f, g) -> SimplicialSet

The double mapping cylinder of the simplicial morphisms ``f: X \\to Y`` and ``g: X \\to \\mathbb{Z}`` (the same source `X`), see the header.
"""
function simplicial_pushout(f::SimplicialMorphism{G,H}, g::SimplicialMorphism{G,K}; name::AbstractString = "simplicial_pushout($(f.source.name))") where {G,H,K}
    f.source === g.source || throw(ArgumentError("pushout: the source of f and g must be the same"))
    X = f.source; Y = f.target; Z = g.target
    XI = cartesian_product(X, delta(1))
    A = ProductSimplex{G,Int}
    PG = Union{P0{A},P1{H},P2{K}}
    basis = (is_effective(XI) && is_effective(Y) && is_effective(Z)) ?
        (n -> PG[vcat(PG[P0{A}(c) for c in XI.basis(n) if !(c.g2 in (1, 2))], PG[P1{H}(y) for y in Y.basis(n)], PG[P2{K}(z) for z in Z.basis(n)])...]) : nothing
    lt = function (a, b)
        ta, tb = ptag(a), ptag(b)
        ta != tb && return ta < tb
        return ta == 0 ? XI.lt(a.old, b.old) : ta == 1 ? Y.lt(a.old, b.old) : Z.lt(a.old, b.old)
    end
    face_fn = function (i, m, gsm)
        if gsm isa P1
            fr = Y.face(i, m, gsm.old)::AbstractSimplex{H}
            return AbstractSimplex{PG}(fr.degeneracy, P1{H}(fr.geometric_simplex))
        elseif gsm isa P2
            fr = Z.face(i, m, gsm.old)::AbstractSimplex{K}
            return AbstractSimplex{PG}(fr.degeneracy, P2{K}(fr.geometric_simplex))
        else
            ab = XI.face(i, m, gsm.old)::AbstractSimplex{A}
            c = ab.geometric_simplex
            if c.g2 == 1
                im = apply(f, AbstractSimplex{G}(ab.degeneracy, c.g1), m - 1)::AbstractSimplex{H}
                return AbstractSimplex{PG}(im.degeneracy, P1{H}(im.geometric_simplex))
            elseif c.g2 == 2
                im = apply(g, AbstractSimplex{G}(ab.degeneracy, c.g1), m - 1)::AbstractSimplex{K}
                return AbstractSimplex{PG}(im.degeneracy, P2{K}(im.geometric_simplex))
            end
            return AbstractSimplex{PG}(ab.degeneracy, P0{A}(c))
        end
    end
    return simplicial_set(PG; face = face_fn, basis = basis, lt = lt, base_point = P1{H}(Y.base_point), name = name, info = (:pushout, f, g))
end

"""
    pushout_equivalence(f, g, EX, EY, EZ; P) -> Equivalence

The effective homology of `simplicial_pushout(f, g)` from equivalences `EX`, `EY`, `EZ` of the chain complexes of `X`, `Y`, `Z` (their left bottoms are the complexes `simplicial_set_chain_complex` of the sets): the equivalence of
`cone2(chi)` (`cone2_equivalence`) with the left reduction carried over to the chain complex of the pushout by the isomorphism of generators.
"""
function pushout_equivalence(f::SimplicialMorphism{G,H}, g::SimplicialMorphism{G,K}, EX::Equivalence, EY::Equivalence, EZ::Equivalence;
                             P::SimplicialSet = simplicial_pushout(f, g)) where {G,H,K}
    X = f.source
    pc = product_complexes(X, delta(1); CX = EX.left_complex)
    rc = remove_covers(X; pc)
    RCE = remove_covers_equivalence(X, EX; pc, rc)
    Eds = direct_sum_equivalence(EY, EZ)
    Esds = suspension2_equivalence(Eds)
    ds, sds = Eds.left_complex, Esds.left_complex
    CP = simplicial_set_chain_complex(P)
    A = ProductSimplex{G,Int}
    PG = typeof(P).parameters[1]
    CY, CZ = EY.left_complex, EZ.left_complex
    # the maps of the header: sigma: rc -> P, rho: P -> ds, shift: ds -> sds (degree +1)
    sigma = build_morphism(rc, CP, 0, (n, id) -> term_combination(n, intern!(interner(CP, n), P0{A}(generator(interner(rc, n), id)))); strategy = :generator, name = "sigma", origin = (:pushout_sigma,))
    rho = build_morphism(CP, ds, 0, (n, id) -> begin
            p = generator(interner(CP, n), id)
            p isa P0 && return zero_combination(n)
            return p isa P1 ? term_combination(n, intern!(interner(ds, n), DirectSumGenerator(Int8(0), intern!(interner(CY, n), p.old)))) :
                              term_combination(n, intern!(interner(ds, n), DirectSumGenerator(Int8(1), intern!(interner(CZ, n), p.old))))
        end; strategy = :generator, name = "rho", origin = (:pushout_rho,))
    shift = build_morphism(ds, sds, 1, (n, id) -> term_combination(n + 1, intern!(interner(sds, n + 1), generator(interner(ds, n), id))); strategy = :generator, name = "shift", origin = (:pushout_shift,))
    chi = compose(shift, compose(rho, compose(differential(CP), sigma)))
    c2 = cone2(chi)
    Ec = cone2_equivalence(chi, Esds, RCE; cone = c2)
    # the isomorphism cone2(chi) <-> P: the generators correspond one to one (tag 0: the generator of Y or Z, tag 1: the interior simplex), with the signs (-1)^n on the generators
    # of Y and Z of degree n and (-1)^(n-1) on the interior simplices of degree n. The signs are needed: the differential of cone2(chi) is
    # -d on the part Sigma2(C(Y) + C(Z)) and `chi - d_rc` on the interior, that of P is +d on Y and Z and `d_rc + rho d` on the interior, so the maps without signs commute with the
    # differentials only when d = 0 on Y, Z and the interior (the spheres); with the signs they do (test/algebra/pushout_algebra.jl, test/simplicial/pushouts.jl).
    fiso = build_morphism(c2, CP, 0, (n, id) -> begin
            c = generator(interner(c2, n), id)
            if c.tag == 0
                d = generator(interner(sds, n + 1), c.id)                 # a generator of ds of degree n
                return make_combination(CP, n, [(d.tag == 0 ? P1{H}(generator(interner(CY, n), d.id)) : P2{K}(generator(interner(CZ, n), d.id)), iseven(n) ? 1 : -1)])
            else
                return make_combination(CP, n, [(P0{A}(generator(interner(rc, n), c.id)), iseven(n) ? -1 : 1)])
            end
        end; strategy = :generator, name = "f_isom", origin = (:pushout_f_isom,))
    giso = build_morphism(CP, c2, 0, (n, id) -> begin
            p = generator(interner(CP, n), id)
            if p isa P0
                return make_combination(c2, n, [(ConeGenerator(Int8(1), intern!(interner(rc, n), p.old)), iseven(n) ? -1 : 1)])
            end
            d = p isa P1 ? DirectSumGenerator(Int8(0), intern!(interner(CY, n), p.old)) : DirectSumGenerator(Int8(1), intern!(interner(CZ, n), p.old))
            return make_combination(c2, n, [(ConeGenerator(Int8(0), intern!(interner(sds, n + 1), d)), iseven(n) ? 1 : -1)])
        end; strategy = :generator, name = "g_isom", origin = (:pushout_g_isom,))
    left = build_reduction(Ec.top_complex, CP, compose(fiso, Ec.left_reduction.f), compose(Ec.left_reduction.g, giso), Ec.left_reduction.h; name = "pushout.l", origin = (:pushout_equivalence, :left_reduction))
    return build_equivalence(left, Ec.right_reduction; name = "pushout_effective_homology($(X.name))", origin = (:pushout_equivalence, X.name))
end

# ---- wedge, join, smash ----

"The one-point simplicial set."
point_simplicial_set(; name::AbstractString = "*") = finite_simplicial_set(["*"], FiniteCell[]; name = name)

"The two maps `* -> X`, `* -> Y` of the wedge, and the one-point set."
function wedge_morphisms(X::SimplicialSet{G}, Y::SimplicialSet{H}) where {G,H}
    u = point_simplicial_set()
    return u, SimplicialMorphism{Int32,G}("triv", u, X, (m, g) -> AbstractSimplex{G}(0, X.base_point)), SimplicialMorphism{Int32,H}("triv", u, Y, (m, g) -> AbstractSimplex{H}(0, Y.base_point))
end

"""
    simplicial_wedge(X, Y) -> SimplicialSet

The pushout of `X <- * -> Y`: the wedge, with the extra edge `* x Delta^1` joining the two base points.
"""
function simplicial_wedge(X::SimplicialSet, Y::SimplicialSet)
    u, f, g = wedge_morphisms(X, Y)
    return simplicial_pushout(f, g; name = "$(X.name)v$(Y.name)")
end

"`simplicial_wedge_equivalence(X, Y, EX, EY; P) -> Equivalence`: the effective homology of `simplicial_wedge(X, Y)` (the equivalences are those of the chain complexes of `X` and `Y`)."
function simplicial_wedge_equivalence(X::SimplicialSet, Y::SimplicialSet, EX::Equivalence, EY::Equivalence; P::SimplicialSet = simplicial_wedge(X, Y))
    u, f, g = wedge_morphisms(X, Y)
    Eu = equivalence_of(minimal_reduction(simplicial_set_chain_complex(u), 0))
    return pushout_equivalence(f, g, Eu, EX, EY; P)
end

"The two projections of `X x Y` and the product."
function join_morphisms(X::SimplicialSet{G}, Y::SimplicialSet{H}) where {G,H}
    P = cartesian_product(X, Y)
    return P, SimplicialMorphism{ProductSimplex{G,H},G}("proj1", P, X, (m, c) -> AbstractSimplex{G}(c.degeneracy1, c.g1)), SimplicialMorphism{ProductSimplex{G,H},H}("proj2", P, Y, (m, c) -> AbstractSimplex{H}(c.degeneracy2, c.g2))
end

"""
    join(X, Y) -> SimplicialSet

The pushout of `X <- X x Y -> Y` (the two projections). The two projections are distinct values even when `X` and `Y` are the same
object, so that the join of a set with itself uses the first projection on one side and the second on the other.
"""
function simplicial_join(X::SimplicialSet, Y::SimplicialSet)
    P, f, g = join_morphisms(X, Y)
    return simplicial_pushout(f, g; name = "$(X.name)*$(Y.name)")
end

"""
    join_equivalence(X, Y, EX, EY; P) -> Equivalence

The effective homology of the join: `pushout_equivalence` with the equivalence of `X x Y` (`cartesian_product_effective_homology`) and those of `X` and `Y`.
"""
function join_equivalence(X::SimplicialSet, Y::SimplicialSet, EX::Equivalence, EY::Equivalence; P::SimplicialSet = simplicial_join(X, Y))
    PXY, f, g = join_morphisms(X, Y)
    pc = product_complexes(X, Y; CX = EX.left_complex, CY = EY.left_complex)
    return pushout_equivalence(f, g, cartesian_product_effective_homology(pc, EX, EY), EX, EY; P)
end

"""
    smash_product(X, Y) -> SimplicialSet

The pushout of `X x Y <- X v Y -> *`.
"""
function smash_morphisms(X::SimplicialSet{G}, Y::SimplicialSet{H}, W::SimplicialSet = simplicial_wedge(X, Y)) where {G,H}
    P = cartesian_product(X, Y)
    u = point_simplicial_set()
    A = ProductSimplex{G,H}
    WG = typeof(W).parameters[1]
    f = SimplicialMorphism{WG,A}("incl", W, P, function (m, gsm)
        gsm isa P1 && return AbstractSimplex{A}(0, A(0, gsm.old, mask(m), Y.base_point))
        gsm isa P2 && return AbstractSimplex{A}(0, A(mask(m), X.base_point, 0, gsm.old))
        return AbstractSimplex{A}(mask(m), P.base_point)
    end)
    g = SimplicialMorphism{WG,Int32}("triv", W, u, (m, gsm) -> AbstractSimplex{Int32}(mask(m), u.base_point))
    return W, P, u, f, g
end
function smash_product(X::SimplicialSet, Y::SimplicialSet)
    W, P, u, f, g = smash_morphisms(X, Y)
    return simplicial_pushout(f, g; name = "$(X.name)^$(Y.name)")
end

"`smash_equivalence(X, Y, EX, EY; S) -> Equivalence`: the effective homology of the smash product (the equivalences of the wedge, of `X x Y` and of the point go into `pushout_equivalence`)."
function smash_equivalence(X::SimplicialSet, Y::SimplicialSet, EX::Equivalence, EY::Equivalence; S::SimplicialSet = smash_product(X, Y))
    W = simplicial_wedge(X, Y)
    W, P, u, f, g = smash_morphisms(X, Y, W)
    EW = simplicial_wedge_equivalence(X, Y, EX, EY; P = W)
    pc = product_complexes(X, Y; CX = EX.left_complex, CY = EY.left_complex)
    Eu = equivalence_of(minimal_reduction(simplicial_set_chain_complex(u), 0))
    return pushout_equivalence(f, g, EW, cartesian_product_effective_homology(pc, EX, EY), Eu; P = S)
end

# ---- the pointed pushout: the double mapping cylinder with its connecting edge collapsed ----

"""
    fibration_projection(fib) -> SimplicialMorphism

The projection of the total space `fibration_total(fib)` onto the base: `(b, f) -> b`.

**Method.** The projection of a twisted Cartesian product onto its base (the first coordinate).

**Reference.** May, Simplicial Objects in Algebraic Topology, Section 18.
"""
fibration_projection(fib::Fibration{G,H}, total::SimplicialSet = fibration_total(fib)) where {G,H} =
    SimplicialMorphism{ProductSimplex{G,H},G}("proj($(fib.name))", total, fib.base, (m, c) -> AbstractSimplex{G}(c.degeneracy1, c.g1))

"The edge `* x Delta^1` of a pushout, and the two base points it joins (`y0` of Y, `z0` of Z): the generators collapsed by `pointed_pushout`."
function connecting_edge(P::SimplicialSet, f::SimplicialMorphism, g::SimplicialMorphism)
    X = f.source
    PG = typeof(P).parameters[1]
    A = ProductSimplex{typeof(X).parameters[1],Int}
    e = P0{A}(A(1, X.base_point, 0, 3))                 # the vertex of X degenerated once, times the edge of Delta^1 (bitmask 3)
    return (e = e, y0 = P1{typeof(f.target).parameters[1]}(f.target.base_point), z0 = P2{typeof(g.target).parameters[1]}(g.target.base_point))
end

"""
    simplicial_pointed_pushout(f, g; P) -> SimplicialSet

The quotient of the pushout `P = simplicial_pushout(f, g)` by the connecting edge `e = * x Delta^1` (and its two end vertices): `Q = P / <e>`, one vertex (that of Y) when `X`, `Y`, `Z` have one, with the
generators of `P` other than `e` and the base point of `Z`; a face that lands on a collapsed simplex is the base point fully degenerated. `Q` is homotopy equivalent to `P` (the quotient by a contractible
subcomplex), and is the pointed double mapping cylinder: the wedge for the one-point `X`, the cofibre (mapping cone) of ``p: X \\to Y`` for `Z = *`.

**Method.** Quotient of a simplicial set by a contractible subcomplex.

**Reference.** Hatcher, Algebraic Topology, Proposition 0.17 (as for the quotient models of InputModels.jl).
"""
function simplicial_pointed_pushout(f::SimplicialMorphism{G,H}, g::SimplicialMorphism{G,K}; P::SimplicialSet = simplicial_pushout(f, g), name::AbstractString = "$(P.name)/e") where {G,H,K}
    c = connecting_edge(P, f, g)
    PG = typeof(P).parameters[1]
    # the generators are compared with their dimension: P1(1) is a vertex of Y and also its 2-simplex when Y = S^2 (the generators of a finite set are indices, which repeat from one dimension to the next)
    gone(x, d) = (d == 1 && x == c.e) || (d == 0 && x == c.z0)
    nb = P.basis === nothing ? nothing : (n -> PG[x for x in P.basis(n) if !gone(x, n)])
    base = P.base_point
    face_fn = function (i, m, x)
        a = P.face(i, m, x)::AbstractSimplex{PG}
        gone(a.geometric_simplex, m - 1 - count_ones(a.degeneracy)) && return AbstractSimplex{PG}(mask(m - 1), base)
        return a
    end
    return simplicial_set(PG; face = face_fn, basis = nb, lt = P.lt, base_point = base, name = name, info = (:pointed_pushout, P))
end

"""
    pointed_pushout_equivalence(f, g, EX, EY, EZ; P, Q, CQ) -> (Equivalence, SimplicialSet)

The pointed pushout `Q` and its effective homology: `C(Q) <= C(P) => C(P)` (the reduction `C(P) => C(Q)` that eliminates the pair `(e, z0)`: `f` sends `z0` to `y0` and `e` to 0, `g` lifts a 1-simplex `p`
to `p - eps beta(p) e` with `beta(p)` the coefficient of `z0` in `d p` and `d e = eps z0 + ...`, `h(z0) = eps e`) composed with `pushout_equivalence`.

**Method.** Elimination of one unit pivot of the differential, the step of EliminationReduction.jl (Gaussian elimination of chain complexes.

**Reference.** Kaczynski-Mrozek-Slusarek 1998).
"""
function pointed_pushout_equivalence(f::SimplicialMorphism{G,H}, g::SimplicialMorphism{G,K}, EX::Equivalence, EY::Equivalence, EZ::Equivalence;
                                     P::SimplicialSet = simplicial_pushout(f, g), Q::SimplicialSet = simplicial_pointed_pushout(f, g; P), CQ::ChainComplex = simplicial_set_chain_complex(Q)) where {G,H,K}
    EP = pushout_equivalence(f, g, EX, EY, EZ; P)
    CP = EP.left_complex
    # CQ is the chain complex of Q, the left bottom of the result (a Space passes its own, Constructions.jl)
    c = connecting_edge(P, f, g)
    ie = intern!(interner(CP, 1), c.e)
    iz = intern!(interner(CP, 0), c.z0)
    iy = intern!(interner(CP, 0), c.y0)
    de = differential_of_generator(CP, 1, ie)
    ε = coeff(de, iz)
    abs(ε) == 1 || throw(ErrorException("pointed_pushout_equivalence: the coefficient of the base point of Z in the boundary of the connecting edge is $ε, not a unit"))
    PGt = typeof(P).parameters[1]
    # f: C(P) -> C(Q): z0 -> y0, e -> 0, the other generators as they are
    fm = build_morphism(CP, CQ, 0, (n, id) -> begin
            x = generator(interner(CP, n), id)
            (n == 1 && x == c.e) && return zero_combination(n)
            (n == 0 && x == c.z0) && return term_combination(n, intern!(interner(CQ, n), c.y0))
            return term_combination(n, intern!(interner(CQ, n), x))
        end; strategy = :generator, name = "pp_f", origin = (:pointed_pushout_f,))
    # g: C(Q) -> C(P): a 1-simplex p goes to p - eps beta(p) e, the others to themselves
    gm = build_morphism(CQ, CP, 0, (n, id) -> begin
            x = generator(interner(CQ, n), id)
            ix = intern!(interner(CP, n), x)
            n == 1 || return term_combination(n, ix)
            β = coeff(differential_of_generator(CP, 1, ix), iz)
            β == 0 && return term_combination(1, ix)
            ids = sort(Int32[ix, ie])
            return combination_from_terms(1, ids, Int[i == ix ? 1 : -ε * β for i in ids])
        end; strategy = :generator, name = "pp_g", origin = (:pointed_pushout_g,))
    hm = build_morphism(CP, CP, 1, (n, id) -> (n == 0 && id == iz) ? combination_from_terms(1, Int32[ie], Int[ε]) : zero_combination(n + 1); strategy = :generator, name = "pp_h", origin = (:pointed_pushout_h,))
    ρ = build_reduction(CP, CQ, fm, gm, hm; name = "pointed_pushout", origin = (:pointed_pushout_reduction,))
    E1 = build_equivalence(ρ, trivial_reduction(CP); name = "pp_left", origin = (:pointed_pushout_equivalence,))
    return compose(E1, EP), Q
end
