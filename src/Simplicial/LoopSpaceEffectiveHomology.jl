# SPDX-License-Identifier: GPL-3.0-or-later
# The effective homology of the loop group GX of a simplicial set X with one vertex and no 1-simplices: GX <= (Cobar(X) (x) twisted tensor product, perturbed) => Cobar(X), composed with the cobar
# construction of the effective homology of X. Method: two pre-reductions from a common perturbed tensor product, each perturbed
# by the basic perturbation lemma.
#
# Notation: C = C(X) with the Alexander-Whitney coproduct (a coalgebra `co`), B = Cobar(co), G = C(GX), U = C (x) G, T = U perturbed by the bottom perturbation `dB` of the Szczarba (Brown) reduction
# `C(X x_tau GX) => T` (`loop_fibration`, `brown_reduction`), `lambda` the left perturbation of B (x) U:
#     lambda([w] (x) (x (x) g)) = sum over the terms x' (x) x'' of the reduced coproduct of x (the term 1 (x) x dropped) of [w | x'] (x) (x'' (x) g)       (the letter at the END of the word)
# and the four complexes on the graded module of B (x) U: B (x) U, TU = B (x) U + lambda, UT = B (x) T, and the common top Hat = B (x) U + lambda + (1 (x) dB) = UT + lambda.
#   left pre-reduction  TU => G:  f([w] (x) (x (x) g)) = g if w and x have degree 0, g(g) = [] (x) (* (x) g),
#                       h([w' | l] (x) (* (x) g)) = [w'] (x) (l (x) g) (the last letter of w moves into the C factor; zero unless x has degree 0 and w is not empty);
#       perturbed by `1 (x) dB` with `special_bpl`;
#   right pre-reduction UT => B:  f([w] (x) u) = [w] if u has degree 0, g([w]) = [w] (x) (* (x) []), h = 1 (x) (the contraction of T), perturbed by lambda with `special_bpl`.
# The equivalence is `GX <= Hat => B` (`loop_space_equivalence`), composed with the cobar construction of the effective homology of X (the equivalence `B <= .. => Cobar(R)`).
#
# Implementation: (1) the Szczarba reduction and the twisted tensor product T are the Brown reduction of the loop fibration (see LoopTwistedProducts.jl); (2) the equivalence of X is an argument
# (`E`, with left bottom the chain complex of X); (3) nothing is changed in place: the morphisms are built on the complexes they belong to and `special_bpl` (Perturbation.jl)
# re-sources its results; the two reductions have tops `perturbed(TU, 1 (x) dB)` and `perturbed(UT, lambda)`, which are
# the same complex on the same graded module; (4) the reduced coproduct drops the term 1 (x) x by its degree (see Cobar.jl); (5) the maps f, g, h are `:generator` and memoised (they are linear).

"""
    LoopSpaceData

The pieces of the equivalence of a loop group, for tests and for the effective homology of iterated loops: `X`, `GX`, the chain complex `C` of `X`, the coalgebra `co`, `B` the cobar construction,
`pc` the product complexes of `X x GX`, `brown` the Szczarba reduction, `dB` its bottom perturbation, `T` the twisted tensor product, the complexes `UU = B (x) U`, `TU`, `UT`, the perturbations
`lambda` and `rho`, the two reductions `left` and `right`, and the equivalence `equivalence` (GX <= Hat => B).
"""
struct LoopSpaceData{G}
    X::SimplicialSet{G}
    GX::SimplicialGroup{Loop{G}}
    C::ChainComplex
    co::Coalgebra
    B::ChainComplex
    pc
    brown::Reduction
    dB::Morphism
    T::ChainComplex
    UU::ChainComplex
    TU::ChainComplex
    UT::ChainComplex
    lambda::Morphism
    rho::Morphism
    pre_left::Reduction
    pre_right::Reduction
    left::Reduction
    right::Reduction
    equivalence::Equivalence
end

"""
    ls_hat_left_perturbation(co, UU, U) -> Morphism

`lambda` of the header, on `UU = B (x) U`.
"""
function ls_hat_left_perturbation(co::Coalgebra, UU::ChainComplex, B::ChainComplex, U::ChainComplex)
    rule = function (n, id)
        t = generator(interner(UU.graded_module, n), id)
        p1 = Int(t.p)
        w = generator(interner(B.graded_module, p1), t.g1)
        u = generator(interner(U.graded_module, n - p1), t.g2)               # u = x (x) g
        q21 = Int(u.p)
        cp = apply_to_generator(co.coproduct, q21, u.g1)
        Tc = interner(co.tensor, q21)
        ids = Int32[]; coefficients = Int[]
        IU = interner(U.graded_module, n - 1)
        for (j, k) in terms(cp)
            s = generator(Tc, j)
            p = Int(s.p); q = q21 - p
            p == 0 && continue                                  # because \\bar{A}: the term 1 (x) x
            check_letter_degree("the left perturbation of a generator of degree $q21", p - 1)
            newb = CobarWord(vcat(w.letters, [CobarGenerator(Int32(p - 1), s.g1)]))
            newp = p1 + p - 1
            pw = intern!(interner(B.graded_module, newp), newb)
            pu = intern!(interner(U.graded_module, n - 1 - newp), TensorGenerator(Int32(q), s.g2, u.g2))
            push!(ids, intern!(interner(UU.graded_module, n - 1), TensorGenerator(Int32(newp), pw, pu))); push!(coefficients, k)
        end
        return combination_from_terms(n - 1, ids, coefficients)
    end
    return build_morphism(UU, UU, -1, rule; strategy = :generator, name = "lambda($(co.name))", origin = (:ls_hat_left_perturbation, co.name))
end

"""
    loop_space_equivalence(X, E; maxiter, GX, cobar_basis = false) -> LoopSpaceData

The equivalence `GX <= Hat => Cobar(X)` for the simplicial set `X` (effective, one vertex, no 1-simplex), `E` an equivalence of the chain complex of `X` (its left bottom the chain complex
`C = simplicial_set_chain_complex(X)`, only used for the cobar construction `equivalence`: this equivalence itself does not use `E`).

`cobar_basis = false` (the default) builds Cobar(C) as a locally effective complex, even though C is effective. Its interners are then filled on demand. With a basis
(`cobar_basis = true`), the first `interner(Cobar(C), n)` that the differential of the right bottom needs (`terms_to_cobar`,
reached from `vertical_cobar_morphism`) enumerates every word of degree n. For the contractible model of ``\\mathbb{CP}^{2}`` that is 28.3 million words in degree 6,
many GiB before the first homology group. No map of the equivalence needs the basis of Cobar(C); the groups are the same either way
(test/loops.jl).
"""
function loop_space_equivalence(X::SimplicialSet{G}; C::ChainComplex = simplicial_set_chain_complex(X), GX::SimplicialGroup{Loop{G}} = loop_space(X), maxiter::Integer = 1000,
                                cobar_basis::Bool = false) where {G}
    co = simplicial_set_coalgebra(X, C)
    Mb = cobar_graded_module(C; effective = cobar_basis)
    B = cobar(co; M = Mb)
    fib = loop_fibration(X, GX)
    pc = product_complexes(X, GX.set; CX = C, CY = simplicial_set_chain_complex(GX.set), effective = false)
    brown, dB = brown_reduction(fib, pc; maxiter)
    T = brown.bottom_complex
    U = pc.TP
    CG = pc.CY
    UU = tensor_product(B, U)
    λ = ls_hat_left_perturbation(co, UU, B, U)
    TU = perturbed(UU, λ)
    UT = tensor_product(B, T; M = UU.graded_module)
    ρ = tensor_product(identity_morphism(B), dB; source = UU, target = UU)
    # ---- the left pre-reduction TU => G
    base_generator_x = intern!(interner(C, 0), C.graded_module.base_generator)
    null_id = intern!(interner(B, 0), NULL_ALLP)
    fl = build_morphism(TU, CG, 0, (n, id) -> begin
            t = generator(interner(UU.graded_module, n), id)
            if t.p == 0
                u = generator(interner(U.graded_module, n), t.g2)
                u.p == 0 && return term_combination(n, u.g2)
            end
            return zero_combination(n)
        end; strategy = :generator, name = "ls_left_f", origin = (:ls_left_f,))
    gl = build_morphism(CG, TU, 0, (n, id) -> begin
            iu = intern!(interner(U.graded_module, n), TensorGenerator(Int32(0), base_generator_x, Int32(id)))
            return term_combination(n, intern!(interner(UU.graded_module, n), TensorGenerator(Int32(0), null_id, iu)))
        end; strategy = :generator, name = "ls_left_g", origin = (:ls_left_g,))
    hl = build_morphism(TU, TU, 1, (n, id) -> begin
            t = generator(interner(UU.graded_module, n), id)
            p1 = Int(t.p)
            p1 == 0 && return zero_combination(n + 1)
            u = generator(interner(U.graded_module, n - p1), t.g2)
            u.p == 0 || return zero_combination(n + 1)
            w = generator(interner(B.graded_module, p1), t.g1)
            last = w.letters[end]
            degrl = Int(last.degree)
            nw = intern!(interner(B.graded_module, p1 - degrl), CobarWord(w.letters[1:end - 1]))
            nu = intern!(interner(U.graded_module, n + 1 - (p1 - degrl)), TensorGenerator(Int32(degrl + 1), last.id, u.g2))
            return term_combination(n + 1, intern!(interner(UU.graded_module, n + 1), TensorGenerator(Int32(p1 - degrl), nw, nu)))
        end; strategy = :generator, name = "ls_left_h", origin = (:ls_left_h,))
    pre_left = build_reduction(TU, CG, fl, gl, hl; name = "ls_pre_left", origin = (:ls_pre_left,))
    left = special_bpl(pre_left, ρ; maxiter)
    # ---- the right pre-reduction UT => B
    base_generator_u = intern!(interner(U.graded_module, 0), TensorGenerator(Int32(0), base_generator_x, intern!(interner(CG, 0), CG.graded_module.base_generator)))
    fr = build_morphism(UT, B, 0, (n, id) -> begin
            t = generator(interner(UT.graded_module, n), id)
            return Int(t.p) == n ? term_combination(n, t.g1) : zero_combination(n)
        end; strategy = :generator, name = "ls_right_f", origin = (:ls_right_f,))
    gr = build_morphism(B, UT, 0, (n, id) -> term_combination(n, intern!(interner(UT.graded_module, n), TensorGenerator(Int32(n), Int32(id), base_generator_u))); strategy = :generator, name = "ls_right_g", origin = (:ls_right_g,))
    hT = tensor_product_contraction(X, brown)
    hr = tensor_product(identity_morphism(B), hT; source = UT, target = UT)
    pre_right = build_reduction(UT, B, fr, gr, hr; name = "ls_pre_right", origin = (:ls_pre_right,))
    right = special_bpl(pre_right, λ; maxiter)
    equivalence = build_equivalence(left, right; name = "loop_space_left_equivalence($(X.name))", origin = (:loop_space_left_equivalence, X.name))
    return LoopSpaceData{G}(X, GX, C, co, B, pc, brown, dB, T, UU, TU, UT, λ, ρ, pre_left, pre_right, left, right, equivalence)
end

"""
    loop_space_effective_homology(X, E; maxiter) -> Equivalence

The effective homology of the loop group of `X`: `GX <= .. => Cobar(R)` for an equivalence `E = (C(X) <= T => R)` of the chain complex of `X` (`E.left_complex` the chain complex `C` of the data),
the composite of `loop_space_equivalence` and `cobar_equivalence(E)`.
"""
function loop_space_effective_homology(X::SimplicialSet, E::Equivalence; maxiter::Integer = 1000, kw...)
    d = loop_space_equivalence(X; C = E.left_complex, maxiter, kw...)
    return compose(d.equivalence, cobar_equivalence(E, d.co; M = d.B.graded_module, maxiter))
end

"""
    loop_space_effective_homology(X, E, n; maxiter) -> (Equivalence, SimplicialGroup)

The effective homology of the `n`-fold loop group of `X` and that group: `loop_space_effective_homology` applied `n` times, each time to the loop group of the previous step (a locally effective simplicial set, 1-reduced as
`X` is `n`-connected) with the equivalence of the previous step as its effective homology.
"""
function loop_space_effective_homology(X::SimplicialSet, E::Equivalence, n::Integer; maxiter::Integer = 1000, kw...)
    n >= 1 || throw(ArgumentError("loop_space_effective_homology: n = $n < 1"))
    Xk, Ek = X, E
    GX = nothing
    for _ in 1:n
        d = loop_space_equivalence(Xk; C = Ek.left_complex, maxiter, kw...)
        Ek = compose(d.equivalence, cobar_equivalence(Ek, d.co; M = d.B.graded_module, maxiter))
        Xk = d.GX.set; GX = d.GX
    end
    return Ek, GX
end
