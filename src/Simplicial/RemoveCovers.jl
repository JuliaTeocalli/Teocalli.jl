# SPDX-License-Identifier: GPL-3.0-or-later
# The chain complex of X x Delta^1 without its two end copies of X, and its effective homology.
# Method: the relative chain complex C(X x I, X x dI) and the reduction of the cone of the inclusion of the covers onto it.
#
# `rc(X)` has the generators `(x, e)` of `X x Delta^1` whose second coordinate is not one of the two vertices of the interval (1 and 2: the two covers `X x {0}` and `X x {1}`), i.e. the cells over the open
# edge, with the differential of the product with the terms on the covers dropped: it is `C(X x I, X x dI)`, the unreduced suspension of `C(X)` up to a shift. Its effective homology
# comes from the AiBjC reduction `cone(i) => rc` of the inclusion `i: X + X -> X x Delta^1` of the covers (the maps of the header below), composed with the effective homology of that cone:
#     i (x, tag 0) = (x, vertex 1), i (x, tag 1) = (x, vertex 2);   rho (x, vertex 1) = (x, tag 0), rho (x, vertex 2) = (x, tag 1), rho (x, edge) = 0;
#     sigma = the inclusion of rc in X x Delta^1;   j = X x Delta^1 -> rc dropping the terms on the covers.
# The equivalence of `X` is an argument; `i`, `rho`, `sigma`, `j` are defined on generators (`:generator`) and memoised.

"""
    remove_covers(X; pc) -> ChainComplex

The chain complex of `X x Delta^1` without the covers (see the header); `pc = product_complexes(X, delta(1))` is shared with `remove_covers_equivalence`.
"""
function remove_covers(X::SimplicialSet{G}; pc::ProductComplexes = product_complexes(X, delta(1))) where {G}
    CB = pc.CP
    M = CB.graded_module
    nb = M.basis === nothing ? nothing : (n -> ProductSimplex{G,Int}[c for c in basis(M, n) if !(c.g2 in (1, 2))])
    R = graded_module(ProductSimplex{G,Int}; basis = nb, lt = M.lt, base_generator = nothing, maxdeg = M.maxdeg, mindeg = M.mindeg, name = "RC($(X.name))")
    dfn = function (n, c)
        ts = generator_terms(CB, differential_of_generator(CB, n, intern!(interner(CB, n), c)))
        return Tuple{ProductSimplex{G,Int},Int}[(h, k) for (h, k) in ts if !(h.g2 in (1, 2))]
    end
    return chain_complex(R, dfn; maxdeg = CB.maxdeg, name = "RC($(X.name))")
end

"""
    remove_covers_equivalence(X, EX; pc, rc) -> Equivalence

`rc <= hat => cone(i)`'s right bottom: the left reduction is the composite of the AiBjC reduction and the left reduction of the cone's equivalence, the right one that of the cone (header). `EX` is an equivalence
of `C(X)` (its left bottom `pc.CX`).
"""
function remove_covers_equivalence(X::SimplicialSet{G}, EX::Equivalence; pc::ProductComplexes = product_complexes(X, delta(1)), rc::ChainComplex = remove_covers(X; pc)) where {G}
    EX.left_complex.graded_module === pc.CX.graded_module || throw(ArgumentError("remove_covers_equivalence: the left bottom of EX is not the chain complex of X"))
    EA = direct_sum_equivalence(EX, EX)
    A = EA.left_complex                                       # X + X (the covers), the left bottom of EA: the very complex the cone's equivalence needs
    B = pc.CP
    cover(tag, n, x) = ProductSimplex{G,Int}(0, x, mask(n), tag == 0 ? 1 : 2)
    i = build_morphism(A, B, 0, (n, id) -> begin
            a = generator(interner(A, n), id)
            return term_combination(n, intern!(interner(B, n), cover(a.tag, n, generator(interner(pc.CX, n), a.id))))
        end; strategy = :generator, name = "i", origin = (:remove_covers_i,))
    rho = build_morphism(B, A, 0, (n, id) -> begin
            c = generator(interner(B, n), id)
            c.g2 == 3 && return zero_combination(n)
            return term_combination(n, intern!(interner(A, n), DirectSumGenerator(Int8(c.g2 == 1 ? 0 : 1), intern!(interner(pc.CX, n), c.g1))))
        end; strategy = :generator, name = "rho", origin = (:remove_covers_rho,))
    sigma = build_morphism(rc, B, 0, (n, id) -> term_combination(n, intern!(interner(B, n), generator(interner(rc, n), id))); strategy = :generator, name = "sigma", origin = (:remove_covers_sigma,))
    j = build_morphism(B, rc, 0, (n, id) -> begin
            c = generator(interner(B, n), id)
            return c.g2 in (1, 2) ? zero_combination(n) : term_combination(n, intern!(interner(rc, n), c))
        end; strategy = :generator, name = "j", origin = (:remove_covers_j,))
    CI = pc.CY
    EI = equivalence_of(minimal_reduction(CI, 1))
    EB = cartesian_product_effective_homology(pc, EX, EI)
    cone_i = cone(i)
    Ec = cone_equivalence(i, EB, EA; cone = cone_i)
    R = cone_quotient_reduction(A, i, rho, B, j, sigma, rc; top_complex = cone_i)
    return build_equivalence(compose(R, Ec.left_reduction), Ec.right_reduction; name = "remove_covers_effective_homology($(X.name))", origin = (:remove_covers_equivalence, X.name))
end
