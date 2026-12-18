# SPDX-License-Identifier: GPL-3.0-or-later
# Twisted Cartesian products B x_tau G and the twisted Eilenberg-Zilber (Brown) reduction.
# Method: the twisted Cartesian product of a simplicial set and a simplicial group, and the basic perturbation lemma applied to the
# Eilenberg-Zilber reduction; ref: May, Simplicial Objects in Algebraic Topology, Section 18; Brown, "The twisted Eilenberg-Zilber theorem" (1965).
#
# Conventions: the twisting operator tau: B -> G has degree -1 (`simplex_rule(m, g)` is an `AbstractSimplex` of dimension m - 1 for the
# nondegenerate generator `g` of dimension m); on an abstract simplex of dimension m it is extended by `tw_a_simplex_rule3`: the unit
# (the base point of G fully degenerated, `mask(m - 1)`) if the last degeneracy eta_{m-1} occurs, otherwise tau of the nondegenerate
# part with the degeneracies put back. The total space B x_tau G has the simplices, order and base point of B x G, the faces d_i
# for i < m of the product, and the last face
#         d_m (b, f) = (d_m b, tau(b) . d_m f)
# with `.` the product of G. Its chain complex is built on the graded module of the product's, so that d_total - d_product is a
# perturbation delta of the product's chain complex, of degree -1:
#         delta = (-1)^m [ (twisted d_m) - (d_m) ]    on dimension m, degenerate terms dropped
# (zero where tau(b) is fully degenerate). The Brown reduction is the basic perturbation lemma applied to the Eilenberg-Zilber reduction
# and delta: C(B x_tau G) => (C(B) (x) C(G))_perturbed. The effective
# homology of the total space composes the trivial left equivalence of the Brown reduction with the tensor product of the equivalences
# of B and G perturbed by the bottom perturbation of the BPL.
#
# (1) Nothing is changed in place: the reduction is re-sourced onto the chain complex of the total space by
# `change_source_target`; (2) the BPL has a bound (Perturbation.jl); (3) the effective
# homologies of the base and the fibre are arguments; (4) Kan complex structure and Kan fillers are not used here;
# (5) the fibre is any `SimplicialGroup`, the only requirement of the construction.

"""
    Fibration{G,H}

A twisting operator `twist: base -> fibre.set` of degree -1 (`SimplicialMorphism{G,H}` whose `simplex_rule(m, g)` has dimension `m - 1`) into a
simplicial group.
"""
struct Fibration{G,H}
    name::String
    base::SimplicialSet{G}
    fibre::SimplicialGroup{H}
    twist::SimplicialMorphism{G,H}
end

"""
    fibration(base, fibre, simplex_rule; name = "") -> Fibration

`simplex_rule(m, g)` gives ``\\tau`` of the nondegenerate generator `g` of dimension ``m \\ge 1`` of `base`, an `AbstractSimplex` of dimension `m - 1` of `fibre.set`.
"""
function fibration(base::SimplicialSet{G}, fibre::SimplicialGroup{H}, simplex_rule::Function; name::AbstractString = "") where {G,H}
    return Fibration{G,H}(isempty(name) ? "$(base.name)x_tau$(fibre.name)" : String(name), base, fibre,
                          SimplicialMorphism{G,H}("tau", base, fibre.set, simplex_rule))
end

"""
    tw_a_simplex_rule3(tau, m, a, base_point) -> AbstractSimplex

``\\tau`` on the abstract simplex `a` of dimension `m`, with the unit `base_point` of the fibre (see the header).
"""
function tw_a_simplex_rule3(tau::SimplicialMorphism{G,H}, m::Integer, a::AbstractSimplex{G}, base_point::H) where {G,H}
    (a.degeneracy >> (Int(m) - 1)) & 1 == 1 && return AbstractSimplex{H}(mask(Int(m) - 1), base_point)
    return nondegenerate(a.degeneracy, tau.simplex_rule(Int(m) - count_ones(a.degeneracy), a.geometric_simplex)::AbstractSimplex{H})
end

"""
    fibration_total_face(fib, i, m, c) -> AbstractSimplex

``d_{i}`` of the nondegenerate simplex `c` of dimension `m` of the total space: the face of the product for `i < m`, the twisted last face for `i = m`.
"""
function fibration_total_face(fib::Fibration{G,H}, i::Integer, m::Integer, c::ProductSimplex{G,H}) where {G,H}
    B, F = fib.base, fib.fibre.set
    i < m && return cartesian_face(B, F, i, m, c)
    b = AbstractSimplex{G}(c.degeneracy1, c.g1); f = AbstractSimplex{H}(c.degeneracy2, c.g2)
    delb = face(B, m, b, m); delf = face(F, m, f, m)
    tau = tw_a_simplex_rule3(fib.twist, m, b, F.base_point)
    return abstract_simplex_acrpr(delb, a_group_multiplication4(fib.fibre, m - 1, tau, delf))
end

"""
    fibration_total(fib) -> SimplicialSet{ProductSimplex{G,H}}

The total space: the basis, order and base point of `base x fibre`, with the twisted last face.
"""
function fibration_total(fib::Fibration{G,H}) where {G,H}
    P = cartesian_product(fib.base, fib.fibre.set)
    return simplicial_set(ProductSimplex{G,H}; face = (i, m, c) -> fibration_total_face(fib, i, m, c), basis = P.basis, lt = P.lt, base_point = P.base_point,
                          maxdeg = P.maxdeg, name = fib.name, info = (:fibration_total, fib))
end

"""
    fibration_dtau_d(fib, pc) -> Morphism

The top perturbation `delta` (degree -1) of the chain complex `pc.CP` of the untwisted product (`pc = product_complexes(base, fibre.set)`): the twisted minus the untwisted last face, with the sign of the header.
"""
function fibration_dtau_d(fib::Fibration{G,H}, pc::ProductComplexes{G,H}) where {G,H}
    B, F = fib.base, fib.fibre.set
    rule = function (n, id)
        n <= 0 && return zero_combination(n - 1)
        c = generator(interner(pc.CP.graded_module, n), id)
        b = AbstractSimplex{G}(c.degeneracy1, c.g1); f = AbstractSimplex{H}(c.degeneracy2, c.g2)
        tau = tw_a_simplex_rule3(fib.twist, n, b, F.base_point)
        tau.degeneracy == mask(n - 1) && return zero_combination(n - 1)
        delb = face(B, n, b, n); delf = face(F, n, f, n)
        acr1 = abstract_simplex_acrpr(delb, delf)
        acr2 = abstract_simplex_acrpr(delb, a_group_multiplication4(fib.fibre, n - 1, tau, delf))
        I = interner(pc.CP.graded_module, n - 1)
        ids = Int32[]; coefficients = Int[]
        acr1.degeneracy == 0 && (push!(ids, intern!(I, acr1.geometric_simplex)); push!(coefficients, iseven(n) ? -1 : 1))      # (-1)^(n+1) * untwisted face
        acr2.degeneracy == 0 && (push!(ids, intern!(I, acr2.geometric_simplex)); push!(coefficients, iseven(n) ? 1 : -1))      # (-1)^n * twisted face
        return combination_from_terms(n - 1, ids, coefficients)
    end
    return build_morphism(pc.CP, pc.CP, -1, rule; strategy = :generator, name = "dtau_d", origin = (:fibration_dtau_d, fib.name))
end

"""
    total_chain_complex(fib, pc) -> ChainComplex

The normalized chain complex of the total space on the graded module of `pc.CP`.
"""
total_chain_complex(fib::Fibration, pc::ProductComplexes) = simplicial_set_chain_complex(fibration_total(fib); M = pc.CP.graded_module)

"""
    brown_reduction(fib, pc) -> (Reduction, Morphism)

The Brown reduction `C(B x_tau G) => (C(B) (x) C(G))_perturbed` and the bottom perturbation of the basic perturbation lemma
(the perturbation of `pc.TP`).

**Method.** Basic perturbation lemma.

**Reference.** Brown, "The twisted Eilenberg-Zilber theorem" (1965).
"""
function brown_reduction(fib::Fibration{G,H}, pc::ProductComplexes{G,H}; maxiter::Integer = 1000) where {G,H}
    total = total_chain_complex(fib, pc)
    ρ, δB = basic_perturbation(eilenberg_zilber(pc), fibration_dtau_d(fib, pc); maxiter)
    new = build_reduction(total, ρ.bottom_complex, change_source_target(ρ.f, total, ρ.bottom_complex), change_source_target(ρ.g, ρ.bottom_complex, total), change_source_target(ρ.h, total, total);
                     name = "brown($(fib.name))", origin = (:brown_reduction, fib.name))
    return new, δB
end

"""
    left_serre_effective_homology(fib, pc) -> (Equivalence, Morphism)

`C(total) <= C(total) => (C(B) (x) C(G))_perturbed`: the trivial left reduction and the Brown reduction; also the bottom perturbation.
"""
function left_serre_effective_homology(fib::Fibration, pc::ProductComplexes; maxiter::Integer = 1000)
    brown, δB = brown_reduction(fib, pc; maxiter)
    return build_equivalence(trivial_reduction(brown.top_complex), brown; name = "left_serre_effective_homology", origin = (:left_serre_effective_homology, fib.name)), δB
end

"""
    bypass_perturbation(δB, n) -> Morphism

`δB` with the value zero, without evaluating anything, on every generator `a (x) b` of its source (a tensor product `C(B) (x) C(G)`) whose first factor `a` has degree `p < n`.

Justification (the bottom perturbation of the Brown reduction of a fibration with fibre ``K(\\pi, n - 1)`` and twisting function ``\\tau``): `delta = dtau_d` is the difference of the
twisted and the untwisted last face of a simplex `(b, f)` of the total space, and it vanishes when ``\\tau (b)`` is the identity of the fibre group. ``\\tau`` is trivial on the simplices
of dimension `<= n - 1`, because the group `K(pi, n - 1)_j` is trivial for `j < n - 1`, and ``\\tau (s_{0} y) = e``, `tau(s_i y) = s_{i-1} tau(y)` give `tau(s_I y) = s_J tau(y)` on a
degeneracy. A generator `a (x) b` with `a` a chain of `p`-simplices, `p < n`, goes through the Eilenberg-Zilber map `g` to a sum of product simplices whose base part is a degeneracy of a
`p`-simplex, so `delta g (a (x) b) = 0`; then every term of the series `sigma = sum (-h delta)^k` after the first is zero and `sigma g (a (x) b) = g (a (x) b)`, hence `delta_B (a (x) b) = f delta sigma g (a (x) b) = 0`.
On K3 (stage 2, fibre `K(Z,1)^22`) these generators are 59 % of degree 4 and 76 % of degree 3, and each cost 55 000 to 133 000 evaluations of maps to return zero.
This is a shortcut of the evaluation, not a different perturbation: the values are those of `delta_B` (test `test/simplicial/bypass.jl`).
"""
function bypass_perturbation(δB::Morphism, n::Integer)
    n <= 0 && return δB
    rule = function (d, id)
        g = generator(interner(δB.source.graded_module, d), id)
        return g.p < n ? zero_combination(d + δB.degree) : apply_to_generator(δB, d, id)
    end
    return build_morphism(δB.source, δB.target, δB.degree, rule; strategy = :generator, name = "bypass($(δB.name))", origin = (:bypass_perturbation, δB, Int(n)))
end

"""
    fibration_total_effective_homology(fib, pc, EB, EG; maxiter = 1000, bypass_below = 0) -> Equivalence

The effective homology of the total space from equivalences `EB: C(B) <= TB => RB` and `EG: C(G) <= TG => RG` (their left bottoms are
`pc.CX`, `pc.CY`): `left_serre_effective_homology` composed with `EB (x) EG` perturbed by the bottom perturbation of the Brown reduction. `bypass_below = n` (0 = off) skips the
evaluation of that perturbation on the generators whose base factor has degree below `n` (`bypass_perturbation`); correct for a fibre ``K(\\pi, n - 1)`` with the twisting
functions of this package.
"""
function fibration_total_effective_homology(fib::Fibration{G,H}, pc::ProductComplexes{G,H}, EB::Equivalence, EG::Equivalence; maxiter::Integer = 1000, bypass_below::Integer = 0) where {G,H}
    (EB.left_complex.graded_module === pc.CX.graded_module && EG.left_complex.graded_module === pc.CY.graded_module) ||
        throw(ArgumentError("fibration_total_effective_homology: the left bottoms of the equivalences are not the chain complexes of the base and the fibre"))
    left, δB = left_serre_effective_homology(fib, pc; maxiter)
    right = perturb(tensor_product(EB, EG; left_complex = pc.TP), bypass_below > 0 ? bypass_perturbation(δB, bypass_below) : δB; maxiter)
    return compose(left, right)
end
