# SPDX-License-Identifier: GPL-3.0-or-later
# The twisted product X x_tau GX (the path fibration of the loop group) and its contracting homotopy.
#
# The twisted product has the simplices of X x GX; its last face is d_m (x, g) = (d_m x, tau(x) . d_m g), with the twisting function tau(x) = the loop with the single letter x (a
# letter of dimension m in the loop group of dimension m - 1; the unit if x is degenerate by the last degeneracy). This is the total space of the fibration
# `X x_tau GX` (`fibration_total`) for the simplicial group GX, and the Szczarba reduction (the Eilenberg-Zilber reduction perturbed by d_tau - d) is the Brown reduction
# (`brown_reduction`), so `loop_fibration`, `fibration_total` and `brown_reduction` give the twisted Cartesian product, the Szczarba reduction and the twisted tensor
# product; `abstract_simplex_loopabsm` (the product tau(x) . loop written out for letters) is tested equal to that product.
# The contraction: with p the projection onto the base, `h` contracts the twisted product to its base point: d h + h d = id - (base point) augmentation (the Kan path fibration PX -> X,
# whose total space is contractible). For a pair (x, g), x in X_n, g in GX_n,
#     hh(x, g) = h_tilde-type terms and the recursive `h_hat` on the letters of g (first letter popped), see below.
#
# Implementation: (1) combinations are accumulated in dictionaries and turned into combinations at the end; (2) the twisted product
# is the general one of fibrations, not rebuilt (see above); `twisted_cartesian_product` is that call; (3) `abstract_simplex_loopabsm` is used only in its test.

"""
    loop_fibration(X, GX) -> Fibration

The path fibration of the loop group: base `X`, fibre `GX = loop_space(X)`, twisting function ``\\tau (m, x)`` = the loop with the single letter `x`.
"""
function loop_fibration(X::SimplicialSet{G}, GX::SimplicialGroup{Loop{G}}) where {G}
    return fibration(X, GX, (m, x) -> AbstractSimplex{Loop{G}}(0, Loop{G}(LoopPower{G}[LoopPower{G}(0, x, 1)])); name = "$(X.name)x_tau$(GX.name)")
end

"""
    abstract_simplex_loopabsm(X, dimension, abstract_simplex, loop_abstract_simplex) -> AbstractSimplex{Loop{G}}

The product `tau(abstract_simplex) . loop_abstract_simplex` of the twisting function of the abstract simplex `abstract_simplex` of dimension `dimension` of `X` and a simplex of the loop group of dimension `dimension - 1`, written out:
the letter is merged into the first letter of the loop if it is the same simplex (cancelling it for exponent -1), else put in front.
"""
function abstract_simplex_loopabsm(X::SimplicialSet{G}, dimension::Integer, a::AbstractSimplex{G}, la::AbstractSimplex{Loop{G}}) where {G}
    (a.degeneracy >> (dimension - 1)) & 1 == 1 && return la
    iloop2 = la.geometric_simplex.list
    isempty(iloop2) && return AbstractSimplex{Loop{G}}(a.degeneracy, Loop{G}(LoopPower{G}[LoopPower{G}(0, a.geometric_simplex, 1)]))
    ap = iloop2[1]
    if a.degeneracy == degeneracy_compose(la.degeneracy, ap.degeneracy) && a.geometric_simplex == ap.geometric_simplex
        if ap.expn == -1
            rest = iloop2[2:end]
            if !isempty(rest)
                lr = normalize_loop(dimension - 1, rest)
                return AbstractSimplex{Loop{G}}(degeneracy_compose(la.degeneracy, lr.degeneracy), lr.geometric_simplex)
            end
            return AbstractSimplex{Loop{G}}(mask(dimension - 1), null_loop(G))
        end
        return AbstractSimplex{Loop{G}}(la.degeneracy, Loop{G}(vcat(LoopPower{G}[LoopPower{G}(ap.degeneracy, ap.geometric_simplex, ap.expn + 1)], iloop2[2:end])))
    end
    degeneracy, d1, d2 = extract_common_degeneracy(a.degeneracy, la.degeneracy)
    lst = d2 == 0 ? iloop2 : LoopPower{G}[LoopPower{G}(degeneracy_compose(d2, p.degeneracy), p.geometric_simplex, p.expn) for p in iloop2]
    return AbstractSimplex{Loop{G}}(degeneracy, Loop{G}(vcat(LoopPower{G}[LoopPower{G}(d1, a.geometric_simplex, 1)], lst)))
end

"""
    twisted_cartesian_product(X, GX) -> SimplicialSet

The twisted Cartesian product ``X \\times_\\tau GX`` of the header.
"""
twisted_cartesian_product(X::SimplicialSet{G}, GX::SimplicialGroup{Loop{G}}) where {G} = fibration_total(loop_fibration(X, GX))

"""
    pop_first_abstract_simplex(dimension, iloop) -> (expn, abstract_simplex or nothing, rest::AbstractSimplex{Loop})

The first letter of a word as an abstract simplex of `X`, its sign (`0` for an empty word) and the rest of the word as a simplex of the loop group of dimension `dimension`: a letter with
exponent beyond +-1 keeps a power one smaller.
"""
function pop_first_abstract_simplex(dimension::Integer, iloop::Vector{LoopPower{G}}) where {G}
    isempty(iloop) && return (0, nothing, AbstractSimplex{Loop{G}}(mask(dimension), null_loop(G)))
    ap = iloop[1]; rest = iloop[2:end]
    popped = AbstractSimplex{G}(ap.degeneracy, ap.geometric_simplex)
    ap.expn < -1 && return (-1, popped, AbstractSimplex{Loop{G}}(0, Loop{G}(vcat(LoopPower{G}[LoopPower{G}(ap.degeneracy, ap.geometric_simplex, ap.expn + 1)], rest))))
    ap.expn > 1 && return (1, popped, AbstractSimplex{Loop{G}}(0, Loop{G}(vcat(LoopPower{G}[LoopPower{G}(ap.degeneracy, ap.geometric_simplex, ap.expn - 1)], rest))))
    return (ap.expn, popped, normalize_loop(dimension, rest))
end

# the combinations of the contraction: dictionaries from simplices of the product to coefficients
const TermDict{G} = Dict{ProductSimplex{G,Loop{G}},Int}
function tadd!(d::Dict, key, c::Integer)
    c == 0 && return d
    v = get(d, key, 0) + Int(c)
    v == 0 ? delete!(d, key) : (d[key] = v)
    return d
end
function tadd!(d::Dict, e::Dict, s::Integer = 1)
    for (k, v) in e; tadd!(d, k, checked_mul(v, s)); end
    return d
end

base_point_p(X::SimplicialSet, n::Integer, a::AbstractSimplex) = a.degeneracy == mask(n) && a.geometric_simplex == X.base_point

"""
    cartesian_contraction_terms(X, n, x, g) -> Dict

The image of the simplex `(x, g)` of dimension `n` of the twisted product under the contracting homotopy, as a dictionary from simplices of dimension `n + 1` to coefficients (`hh` of the header:
`h_tilde` is the prism term over the faces of `x`, `h_hat` the recursion over the letters of `g`).
"""
function cartesian_contraction_terms(X::SimplicialSet{G}, n::Integer, x::AbstractSimplex{G}, g::AbstractSimplex{Loop{G}}) where {G}
    function h_tilde(xn1::AbstractSimplex{G}, gn::AbstractSimplex{Loop{G}})
        res = TermDict{G}()
        base_point_p(X, n + 1, xn1) && return res
        degeneracy = 0; sign = iseven(n) ? -1 : 1; del = xn1
        for i in n:-1:0
            a1 = nondegenerate(degeneracy, del); l2 = degenerate1(i, gn)
            (a1.degeneracy & l2.degeneracy) == 0 && tadd!(res, ProductSimplex{G,Loop{G}}(a1.degeneracy, a1.geometric_simplex, l2.degeneracy, l2.geometric_simplex), sign)
            degeneracy += 1 << i; sign = -sign
            del = face(X, i, del, i + 1)
        end
        return res
    end
    function h_hat(gl::Vector{LoopPower{G}})
        expn, y, gp = pop_first_abstract_simplex(n, gl)
        expn == 0 && return TermDict{G}()
        if expn == 1
            ht = h_tilde(y, gp)
            tadd!(ht, h_tilde(degenerate1(n, face(X, n + 1, y, n + 1)), AbstractSimplex{Loop{G}}(0, Loop{G}(gl))), -1)
            gp.degeneracy > 0 && return ht
            return tadd!(h_hat(gp.geometric_simplex.list), ht)
        else
            nextx = face(X, n + 1, y, n + 1)
            ht = h_tilde(y, AbstractSimplex{Loop{G}}(0, Loop{G}(gl)))
            if (nextx.degeneracy & gp.degeneracy) == 0
                r = hh(nextx, gp)
                return tadd!(r, ht, -1)
            end
            res = TermDict{G}()
            return tadd!(res, ht, -1)
        end
    end
    function hh(xn::AbstractSimplex{G}, gn::AbstractSimplex{Loop{G}})
        if base_point_p(X, n, xn)
            gn.degeneracy > 0 && return TermDict{G}()
            return h_hat(gn.geometric_simplex.list)
        end
        if gn.degeneracy > 0
            return h_tilde(degenerate1(n, xn), gn)
        end
        return tadd!(h_hat(gn.geometric_simplex.list), h_tilde(degenerate1(n, xn), gn))
    end
    return hh(x, g)
end

"""
    cartesian_contraction(X, total) -> Morphism

The contracting homotopy of the chain complex `total` of the twisted product, a morphism of degree +1.
"""
function cartesian_contraction(X::SimplicialSet{G}, total::ChainComplex) where {G}
    rule = function (n, id)
        c = generator(interner(total.graded_module, n), id)
        res = cartesian_contraction_terms(X, n, AbstractSimplex{G}(c.degeneracy1, c.g1), AbstractSimplex{Loop{G}}(c.degeneracy2, c.g2))
        return make_combination(total, n + 1, Tuple{ProductSimplex{G,Loop{G}},Int}[(k, v) for (k, v) in res])
    end
    return build_morphism(total, total, 1, rule; strategy = :generator, name = "contraction($(X.name))", origin = (:cartesian_contraction, X.name))
end

"""
    tensor_product_contraction(X, brown, total) -> Morphism

The contraction transported to the twisted tensor product: `f . h . g` with `(f, g)` the maps of the Szczarba (Brown) reduction `brown: total => T`.
"""
tensor_product_contraction(X::SimplicialSet, brown::Reduction) = compose(brown.f, compose(cartesian_contraction(X, brown.top_complex), brown.g))
