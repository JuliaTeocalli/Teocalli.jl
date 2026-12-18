# SPDX-License-Identifier: GPL-3.0-or-later
# The Eilenberg-Zilber reduction C(X x Y) => C(X) (x) C(Y) (Alexander-Whitney map, shuffle map and homotopy) and the effective
# homology of a Cartesian product.
#
# Conventions: f = AW: C(X x Y) -> C(X) (x) C(Y) (degree 0), g = EML: C(X) (x) C(Y) -> C(X x Y) (degree 0) and
# h = PHI: C(X x Y) -> C(X x Y) (degree +1), the reduction identities f g = 1, g f + d h + h d = 1, f h = h g = h h = 0 being those of
# Reductions.jl. For a simplex (x, y) = (s_degeneracy1 g1, s_degeneracy2 g2) of dimension n:
#   AW(x, y) = sum_{p=0..n} front_p(x) (x) back_{n-p}(y), front_p = d_{p+1} ... d_n, back_q = d_0^{n-q}, terms with a degenerate
#     factor dropped, coefficient +1;
#   EML(a (x) b) = sum over the degeneracy1 with n - p bits (p = |a|), degeneracy2 = mask(n) - degeneracy1, of shuffle_sign(degeneracy2) (s_degeneracy1 a, s_degeneracy2 b);
#     `shuffle_sign` is the loop of the docstring below;
#   PHI(x, y), in two steps: for alpha = n .. 1 and beta = 0 .. alpha - 1, with i = alpha - beta, the pair
#     (eta_{i-1} front_alpha(x), d_{i} ... d_{alpha-1} y after beta faces) of dimensions (alpha + 1, n - beta), sign (-1)^(alpha + beta),
#     is kept when neither operator reaches bit i and they have no common bit; the kept pairs, filed under (alpha + 1, n - beta), are
#     then shuffled into dimension n + 1: for each i = 1 .. n and each degeneracy1 <= mask(n - i + 1), p = n + 1 - |degeneracy1|,
#     q = n + 1 + i - p, degeneracy2 = mask(n - i + 1) - degeneracy1, the pairs filed under (p, q) get degeneracy1 << i and degeneracy2 << i added to their
#     operators, with the sign shuffle_sign(degeneracy2). No reference is given for this formula of PHI; the docstrings describe the code only.
# The effective homology of X x Y from effective homologies of X and Y: `left_cartesian_product_effective_homology` composed with the tensor
# product of the two equivalences (bicones, Bicones.jl).
#
# Implementation: AW, EML and PHI are `:generator` morphisms with a memo (the formulas are linear, so the images of generators
# determine them); EML acts on each generator, without assuming the terms of a combination sorted by their first degree; the terms
# of PHI are collected as lists and summed at the end; the effective homology of the factors must be given as equivalences whose left
# bottom is the chain complex of the factor.

"""
    shuffle_sign(degeneracy) -> Int

Starting with `factor = -1` and `rslt = 1`, the bits of `degeneracy` below its top set
bit are read from the top: a set bit negates `factor`, a clear bit multiplies `rslt` by `factor`.
"""
function shuffle_sign(degeneracy::Integer)
    rslt = 1; factor = -1
    for bit in (Base.top_set_bit(degeneracy) - 2):-1:0
        if (degeneracy >> bit) & 1 == 1
            factor = -factor
        else
            rslt *= factor
        end
    end
    return rslt
end

"""
    ProductComplexes

The objects of the Eilenberg-Zilber reduction of `X x Y`: the simplicial sets, their normalized chain complexes `CX`, `CY`, the
product `P = X x Y` with its chain complex ``\\mathbb{CP}``, and the tensor product `TP = CX (x) CY`. Every morphism of this file is between
these graded modules, so that results can be composed.
"""
struct ProductComplexes{G,H}
    X::SimplicialSet{G}
    Y::SimplicialSet{H}
    CX::ChainComplex{G}
    CY::ChainComplex{H}
    P::SimplicialSet{ProductSimplex{G,H}}
    CP::ChainComplex{ProductSimplex{G,H}}
    TP::ChainComplex{TensorGenerator}
end

"""
    product_complexes(X, Y; CX = simplicial_set_chain_complex(X), CY = simplicial_set_chain_complex(Y)) -> ProductComplexes
"""
function product_complexes(X::SimplicialSet{G}, Y::SimplicialSet{H}; CX = simplicial_set_chain_complex(X), CY = simplicial_set_chain_complex(Y), effective::Bool = true) where {G,H}
    P = cartesian_product(X, Y; effective)
    return ProductComplexes{G,H}(X, Y, CX, CY, P, simplicial_set_chain_complex(P), tensor_product(CX, CY))
end

"""
    eml(pc) -> Morphism

`EML: C(X) (x) C(Y) -> C(X x Y)`, degree 0 (see the header): the shuffle map.
"""
function eml(pc::ProductComplexes{G,H}) where {G,H}
    rule = function (n, id)
        t = generator(interner(pc.TP.graded_module, n), id)
        p = Int(t.p)
        g1 = generator(interner(pc.CX.graded_module, p), t.g1)
        g2 = generator(interner(pc.CY.graded_module, n - p), t.g2)
        I = interner(pc.CP.graded_module, n)
        full = mask(n)
        ids = Int32[]; coefficients = Int[]
        for degeneracy1 in 0:full
            count_ones(degeneracy1) == n - p || continue
            degeneracy2 = full - degeneracy1
            push!(ids, intern!(I, ProductSimplex{G,H}(degeneracy1, g1, degeneracy2, g2)))
            push!(coefficients, shuffle_sign(degeneracy2))
        end
        return combination_from_terms(n, ids, coefficients)
    end
    return build_morphism(pc.TP, pc.CP, 0, rule; strategy = :generator, name = "eml", origin = (:eml, pc.X.name, pc.Y.name))
end

"""
    aw(pc) -> Morphism

`AW: C(X x Y) -> C(X) (x) C(Y)`, degree 0 (see the header): the Alexander-Whitney map.
"""
function aw(pc::ProductComplexes{G,H}) where {G,H}
    rule = function (n, id)
        c = generator(interner(pc.CP.graded_module, n), id)
        a1 = AbstractSimplex{G}(c.degeneracy1, c.g1)
        back = Vector{AbstractSimplex{H}}(undef, n + 1)               # back[k + 1] = d_0^k y, of dimension n - k
        back[1] = AbstractSimplex{H}(c.degeneracy2, c.g2)
        for k in 1:n
            back[k + 1] = face(pc.Y, 0, back[k], n - k + 1)
        end
        ids = Int32[]; coefficients = Int[]
        front = a1                                         # front_p(x) = d_{p+1} ... d_n x, of dimension p
        for p in n:-1:0
            b = back[p + 1]                                # d_0^p y, of dimension n - p
            if !(is_degenerate(front) || is_degenerate(b))
                i1 = intern!(interner(pc.CX.graded_module, p), front.geometric_simplex)
                i2 = intern!(interner(pc.CY.graded_module, n - p), b.geometric_simplex)
                push!(ids, intern!(interner(pc.TP.graded_module, n), TensorGenerator(p, i1, i2))); push!(coefficients, 1)
            end
            p >= 1 && (front = face(pc.X, p, front, p))
        end
        return combination_from_terms(n, ids, coefficients)
    end
    return build_morphism(pc.CP, pc.TP, 0, rule; strategy = :generator, name = "aw", origin = (:aw, pc.X.name, pc.Y.name))
end

"""
    phi(pc) -> Morphism

`PHI: C(X x Y) -> C(X x Y)`, degree +1 (see the header): the homotopy of the Eilenberg-Zilber reduction.
"""
function phi(pc::ProductComplexes{G,H}) where {G,H}
    P = ProductSimplex{G,H}
    rule = function (n, id)
        c = generator(interner(pc.CP.graded_module, n), id)
        pairs = Dict{Tuple{Int,Int},Vector{Tuple{Int,P}}}()          # the kept pairs, filed under (p, q)
        left = AbstractSimplex{G}(c.degeneracy1, c.g1)
        for alpha in n:-1:1                                          # left = front_alpha(x), of dimension alpha
            right = AbstractSimplex{H}(c.degeneracy2, c.g2)
            sgn = iseven(alpha) ? 1 : -1
            for beta in 0:alpha - 1
                i = alpha - beta
                a1 = degenerate1(i - 1, left)
                d1, d2 = a1.degeneracy, right.degeneracy
                if !(Base.top_set_bit(d1) > i || Base.top_set_bit(d2) > i || (d1 & d2) != 0)
                    push!(get!(() -> Tuple{Int,P}[], pairs, (alpha + 1, n - beta)), (sgn, P(d1, a1.geometric_simplex, d2, right.geometric_simplex)))
                end
                sgn = -sgn
                right = face(pc.Y, i - 1, right, n - beta)
            end
            left = face(pc.X, alpha, left, alpha)
        end
        I = interner(pc.CP.graded_module, n + 1)
        ids = Int32[]; coefficients = Int[]
        for i in 1:n
            maski = mask(n) >> (i - 1)
            for degeneracy1 in 0:maski
                p = n + 1 - count_ones(degeneracy1)
                p == i && continue
                q = n + 1 + i - p
                lst = get(pairs, (p, q), nothing)
                lst === nothing && continue
                degeneracy2 = maski - degeneracy1
                sg = shuffle_sign(degeneracy2)
                for (k, cr) in lst
                    push!(ids, intern!(I, P(cr.degeneracy1 + (degeneracy1 << i), cr.g1, cr.degeneracy2 + (degeneracy2 << i), cr.g2)))
                    push!(coefficients, checked_mul(sg, k))
                end
            end
        end
        return combination_from_terms(n + 1, ids, coefficients)
    end
    return build_morphism(pc.CP, pc.CP, 1, rule; strategy = :generator, name = "phi", origin = (:phi, pc.X.name, pc.Y.name))
end

"""
    eilenberg_zilber(pc) -> Reduction

The reduction `C(X x Y) => C(X) (x) C(Y)` with f = AW, g = EML, h = PHI.

**Method.** The Eilenberg-Zilber theorem.

**Reference.** May, "Simplicial objects in algebraic topology" (1967).
"""
eilenberg_zilber(pc::ProductComplexes) =
    build_reduction(pc.CP, pc.TP, aw(pc), eml(pc), phi(pc); name = "EZ($(pc.X.name),$(pc.Y.name))", origin = (:eilenberg_zilber, pc.X.name, pc.Y.name))

"""
    left_cartesian_product_effective_homology(pc) -> Equivalence

`C(X x Y) <= C(X x Y) => C(X) (x) C(Y)`: the trivial reduction on the left and the Eilenberg-Zilber reduction on the right.
"""
left_cartesian_product_effective_homology(pc::ProductComplexes) = build_equivalence(trivial_reduction(pc.CP), eilenberg_zilber(pc); name = "left_cartesian_product_effective_homology", origin = (:left_cartesian_product_effective_homology,))

"""
    cartesian_product_effective_homology(pc, EX, EY) -> Equivalence

The effective homology of `X x Y` from those of the factors: `EX`, `EY` are equivalences `C(X) <= TX => RX`, `C(Y) <= TY => RY` (their
left bottoms are `pc.CX`, `pc.CY`); the result is `C(X x Y) <= B => RX (x) RY`, the composite of `left_cartesian_product_effective_homology` and
`EX (x) EY`.
"""
function cartesian_product_effective_homology(pc::ProductComplexes, EX::Equivalence, EY::Equivalence)
    (EX.left_complex.graded_module === pc.CX.graded_module && EY.left_complex.graded_module === pc.CY.graded_module) ||
        throw(ArgumentError("cartesian_product_effective_homology: the left bottoms of the factor equivalences are not the chain complexes of the factors"))
    return compose(left_cartesian_product_effective_homology(pc), tensor_product(EX, EY; left_complex = pc.TP))
end
