# SPDX-License-Identifier: GPL-3.0-or-later
# Algebras and the bar construction: the bar of a reduced algebra, and the vertical bar of chain complexes, morphisms, reductions and
# homotopy equivalences, with the horizontal differential added as a perturbation.
#
# Conventions. A generator of the bar construction of a reduced algebra A (A_0 = Z only) is a list [a_1|...|a_k] of generators
# of A of positive degree; a_i carries its *bar degree* e_i = |a_i| + 1 >= 2 and the degree of the list is sum e_i. Vertical differential
#   d_v [a_1|...|a_k] = sum_i -(-1)^(e_1 + ... + e_(i-1)) [a_1|..|d a_i|..|a_k],
# horizontal differential (the product of A)
#   d_h [a_1|...|a_k] = sum_(i<k) (-1)^(e_1 + ... + e_i) [a_1|..|a_i a_(i+1)|..|a_k],
# total differential d_v + d_h. The order of generators is by length, then lexicographically by (bar degree, order of A) at each position.
# A generator of the algebra inside a bar is an *id* of the algebra's interner (of degree e - 1), not the generator itself.
#
# The bar construction only sees the generators of positive degree: the vertical differential drops the terms of degree 0 of a boundary
# (items of bar degree 1 are not in the basis; for a reduced algebra there are none). That is the
# bar construction of the complex C / C_0, a complex. It is a reduction-preserving construction only when C_0 = Z and d C_1 = 0 (reduced): the
# cylinders of K(Z/m,1), whose degree 0 has two generators, are therefore replaced by their quotient T/Q before the bar is taken (`CylQuotient`,
# Resolutions.jl).
#
# Further conventions: the items of a bar are ids, not generators; an algebra is a complex with a product `aprd: C (x) C -> C` given as a
# morphism on the tensor product complex; the generators of degree 0 of the algebra are not in the bar basis, and the degree 0 terms of the
# boundaries are dropped too (see above); the vertical bar of an effective complex is effective (all bars of the given degree, sorted by the
# order above); the maxdeg of a bar is the maxdeg of the algebra plus 1; there is no check that d is a derivation or `aprd` associative (the
# tests check them).

"A bar generator item: bar degree `degree` (= algebra degree + 1) and the id of the algebra generator."
struct BarGenerator
    degree::Int32
    id::Int32
end

"A generator [a_1|...|a_k] of a bar construction."
struct BarWord
    items::Vector{BarGenerator}
end
Base.:(==)(a::BarWord, b::BarWord) = a.items == b.items
Base.hash(a::BarWord, h::UInt) = hash(a.items, hash(:BarWord, h))
Base.show(io::IO, a::BarWord) = print(io, "<<Abar", join(("[$(b.degree) $(b.id)]" for b in a.items), ""), ">>")
abar_degree(a::BarWord) = sum((Int(b.degree) for b in a.items); init = 0)

"""
    Algebra{G}

A reduced differential graded algebra: the chain complex `chains`, the tensor product complex `tp = chains (x) chains` and the product
`aprd: tp -> chains` (a chain map of degree 0, associative, with the unit in degree 0 understood).
"""
struct Algebra{G}
    name::String
    chains::ChainComplex{G}
    tp::ChainComplex{TensorGenerator}
    aprd::Morphism
end

"""
    bar_lt(C) -> Function

The order of the bar generators over `C`: by length, then at each position by bar degree and then by the order of the algebra's generators
(ids for an effective `C`, whose ids follow its order).
"""
function bar_lt(C::ChainComplex)
    eff = is_effective(C)
    return function (a1::BarWord, a2::BarWord)
        n1, n2 = length(a1.items), length(a2.items)
        n1 != n2 && return n1 < n2
        for (b1, b2) in zip(a1.items, a2.items)
            b1.degree != b2.degree && return b1.degree < b2.degree
            if b1.id != b2.id
                eff && return b1.id < b2.id
                I = interner(C.graded_module, Int(b1.degree) - 1)
                return C.graded_module.lt(generator(I, b1.id), generator(I, b2.id))
            end
        end
        return false
    end
end

"""
    bar_basis_list(C, n) -> Vector{BarWord}

All bar generators of degree `n` over the effective complex `C`: the empty bar in degree 0, none in degree 1, otherwise the lists of
generators of positive degree whose bar degrees add up to `n`.
"""
function bar_basis_list(C::ChainComplex, n::Integer)
    n == 0 && return [BarWord(BarGenerator[])]
    n < 2 && return BarWord[]
    out = BarWord[]; acc = BarGenerator[]
    function rec(rem)
        if rem == 0
            push!(out, BarWord(copy(acc))); return
        end
        for e in 2:rem
            (rem - e == 0 || rem - e >= 2) || continue
            for id in 1:generator_count(C, e - 1)
                push!(acc, BarGenerator(e, id)); rec(rem - e); pop!(acc)
            end
        end
    end
    rec(Int(n))
    return out
end

"The graded module of the bar construction over `C`."
function bar_graded_module(C::ChainComplex; name::AbstractString = "bar($(C.name))")
    maxdeg = C.maxdeg >= NO_MAXDEG ? NO_MAXDEG : C.maxdeg + 1
    return graded_module(BarWord; basis = is_effective(C) ? (n -> bar_basis_list(C, n)) : nothing, lt = bar_lt(C), base_generator = BarWord(BarGenerator[]),
                         maxdeg = maxdeg, name = name)
end

"""
    vertical_bar(C) -> ChainComplex{BarWord}

The bar construction of the chain complex `C` with the vertical differential only (the one induced by the differential of `C`).
The terms of degree 0 of a boundary are dropped, so for a complex whose degree 0 is not just the base point this is the bar construction of `C / C_0`.
"""
function vertical_bar(C::ChainComplex; name::AbstractString = "vertical_bar($(C.name))")
    M = bar_graded_module(C; name = name)
    dfn = function (n, a::BarWord)
        ts = Tuple{BarWord,Int}[]
        s = 0
        for (i, b) in enumerate(a.items)
            e = Int(b.degree)
            d = differential_of_generator(C, e - 1, b.id)
            if !iszero(d) && e - 2 >= 1       # degree 0 parts of a boundary are dropped (the quotient complex C / C_0, see the header)
                sgn = isodd(s) ? 1 : -1
                for (id2, k) in terms(d)
                    items = copy(a.items); items[i] = BarGenerator(e - 1, id2)
                    push!(ts, (BarWord(items), sgn * k))
                end
            end
            s += e
        end
        return ts
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = name)
end

"""
    bar_horizontal_differential(A, VB) -> Morphism

The horizontal differential of the bar construction of the algebra `A` (degree -1) on `VB = vertical_bar(A.chains)`: the product of
neighbours, with the sign `(-1)^(e_1 + ... + e_i)` for the product of the `i`-th and `(i+1)`-st.
"""
function bar_horizontal_differential(A::Algebra, VB::ChainComplex)
    VB.graded_module isa GradedModule{BarWord} || throw(ArgumentError("bar_horizontal_differential: $(VB.name) is not a bar construction"))
    rule = function (n, id)
        a = generator(interner(VB.graded_module, n), id)
        I = interner(VB.graded_module, n - 1)
        ids = Int32[]; coefficients = Int[]
        s = 0
        for i in 1:length(a.items) - 1
            e1, e2 = Int(a.items[i].degree), Int(a.items[i + 1].degree)
            s += e1
            p, q = e1 - 1, e2 - 1
            tid = intern!(interner(A.tp.graded_module, p + q), TensorGenerator(p, a.items[i].id, a.items[i + 1].id))
            for (cid, k) in terms(apply_to_generator(A.aprd, p + q, tid))
                items = vcat(a.items[1:i - 1], [BarGenerator(e1 + e2 - 1, cid)], a.items[i + 2:end])
                push!(ids, intern!(I, BarWord(items))); push!(coefficients, isodd(s) ? -k : k)
            end
        end
        return combination_from_terms(n - 1, ids, coefficients)
    end
    return build_morphism(VB, VB, -1, rule; strategy = :generator, name = "bar_horizontal_differential", origin = (:bar_horizontal_differential, A.name))
end

"""
    bar(A, VB = vertical_bar(A.chains)) -> ChainComplex{BarWord}

The bar construction of the algebra `A`: `VB` with the horizontal differential added; it has the graded module of `VB`.
"""
function bar(A::Algebra, VB::ChainComplex = vertical_bar(A.chains))
    return perturbed(VB, bar_horizontal_differential(A, VB))
end

"""
    vertical_bar(f, VBs, VBt) -> Morphism

The bar construction of a morphism of degree 0 (the tensor power ``f^{k}``, no signs) from `VBs = vertical_bar(f.source)` to `VBt = vertical_bar(f.target)`.
"""
function vertical_bar(f::Morphism, VBs::ChainComplex, VBt::ChainComplex)
    f.degree == 0 || throw(ArgumentError("vertical_bar: the morphism $(f.name) has degree $(f.degree), expected 0"))
    is_identity_morphism(f) && VBs.graded_module === VBt.graded_module && return identity_morphism(VBs)
    rule = function (n, id)
        a = generator(interner(VBs.graded_module, n), id)
        terms_ = Tuple{Vector{BarGenerator},Int}[(BarGenerator[], 1)]
        for b in a.items
            img = apply_to_generator(f, Int(b.degree) - 1, b.id)
            terms_ = Tuple{Vector{BarGenerator},Int}[(vcat(items, [BarGenerator(b.degree, j)]), checked_mul(c, k)) for (items, c) in terms_ for (j, k) in terms(img)]
        end
        I = interner(VBt.graded_module, n)
        return combination_from_terms(n, Int32[intern!(I, BarWord(items)) for (items, _) in terms_], Int[c for (_, c) in terms_])
    end
    return build_morphism(VBs, VBt, 0, rule; strategy = :generator, name = "vertical_bar($(f.name))", origin = (:vertical_bar, f))
end

"""
    homotopy_vertical_bar(h, gf, VB) -> Morphism

The homotopy of the bar of a reduction on `VB = vertical_bar(top_complex)` (`h` of degree +1 and `gf = g f` of degree 0 on `top_complex`):
`h'[a_1|r] = (-1)^(e_1) [gf(a_1)|h'(r)] - [h(a_1)|r]`, `h'[] = 0`.
"""
function homotopy_vertical_bar(h::Morphism, gf::Morphism, VB::ChainComplex)
    (h.degree == 1 && gf.degree == 0) || throw(ArgumentError("homotopy_vertical_bar: degrees $((h.degree, gf.degree)), expected (1, 0)"))
    function H(items::AbstractVector{BarGenerator})
        out = Tuple{Vector{BarGenerator},Int}[]
        isempty(items) && return out
        b = items[1]; r = items[2:end]; e = Int(b.degree)
        gfa = apply_to_generator(gf, e - 1, b.id)
        if !iszero(gfa)
            Hr = H(r)
            sgn = isodd(e) ? -1 : 1
            for (j, k) in terms(gfa), (items2, c) in Hr
                push!(out, (vcat([BarGenerator(e, j)], items2), checked_mul(sgn, checked_mul(k, c))))
            end
        end
        for (j, k) in terms(apply_to_generator(h, e - 1, b.id))
            push!(out, (vcat([BarGenerator(e + 1, j)], r), checked_neg(k)))
        end
        return out
    end
    rule = function (n, id)
        a = generator(interner(VB.graded_module, n), id)
        ts = H(a.items)
        I = interner(VB.graded_module, n + 1)
        return combination_from_terms(n + 1, Int32[intern!(I, BarWord(items)) for (items, _) in ts], Int[c for (_, c) in ts])
    end
    return build_morphism(VB, VB, 1, rule; strategy = :generator, name = "homotopy_vertical_bar($(h.name))", origin = (:homotopy_vertical_bar, h, gf))
end

"""
    vertical_bar(ρ, VBt, VBb) -> Reduction

The bar of the reduction `ρ: top_complex => bottom_complex` between `VBt = vertical_bar(ρ.top_complex)` and `VBb = vertical_bar(ρ.bottom_complex)`: `f' = bar f`, `g' = bar g`,
`h' = homotopy_vertical_bar(h, g f)`. A trivial reduction gives the trivial reduction.
"""
function vertical_bar(ρ::Reduction, VBt::ChainComplex, VBb::ChainComplex)
    is_trivial_reduction(ρ) && return trivial_reduction(VBt)
    f = vertical_bar(ρ.f, VBt, VBb); g = vertical_bar(ρ.g, VBb, VBt)
    h = homotopy_vertical_bar(ρ.h, compose(ρ.g, ρ.f), VBt)
    return build_reduction(VBt, VBb, f, g, h; name = "vertical_bar($(ρ.name))", origin = (:vertical_bar, ρ))
end

"""
    bar(E, A) -> Equivalence

The bar construction of the equivalence `E: A.chains <= T => R` (whose left bottom must be the algebra's complex): the vertical bar of
both reductions, then the horizontal differential of `A` added as a perturbation of the left bottom (the easy lemma on the left, the basic
lemma on the right). Pass `VB = vertical_bar(A.chains)` to share the graded module with `bar(A, VB)`. Its left bottom is `bar(A)`; the right bottom is the bar of `R` with the transported differential.
"""
function bar(E::Equivalence, A::Algebra; VB::ChainComplex = vertical_bar(E.left_complex), maxiter::Integer = 1000)
    E.left_complex === A.chains || throw(ArgumentError("bar: the left bottom of the equivalence is not the complex of the algebra $(A.name)"))
    VBl = VB
    VBt = E.top_complex === E.left_complex ? VBl : vertical_bar(E.top_complex)
    VBr = E.right_complex === E.left_complex ? VBl : E.right_complex === E.top_complex ? VBt : vertical_bar(E.right_complex)
    V = build_equivalence(vertical_bar(E.left_reduction, VBt, VBl), vertical_bar(E.right_reduction, VBt, VBr); name = "vertical_bar($(E.name))", origin = (:vertical_bar, E))
    return perturb(V, bar_horizontal_differential(A, VBl); maxiter)
end
