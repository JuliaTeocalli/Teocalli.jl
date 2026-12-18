# SPDX-License-Identifier: GPL-3.0-or-later
# The effective homology of the classifying space W̄G of a simplicial abelian group G with effective homology, and the iteration
# K(pi, n + 1) = W̄ K(pi, n). Method: the contractible twisted product W x_tau G, two perturbed reductions from a common
# complex Hat to C(W) and to bar(C(G)), composed with the bar construction of the effective homology of G.
#
# Notation. G a simplicial abelian group with effective homology E: C(G) <= T => R (E.left_complex = C(G), an algebra), W = W̄G, C(W) its chain complex,
# B = bar(C(G)) the bar construction of the algebra (total differential), fib the fibration W -> G with tau(gbar) = the first item, brown the
# Brown reduction C(W x_tau G) => (C(W) (x) C(G))' with bottom perturbation dB. With TP = C(W) (x) C(G) (untwisted) and TP' the same module with
# the perturbation:
#     U = TP (x) B  (untwisted),  T_U = TP' (x) B,  dR(w (x) g (x) [b_1|r]) = (-1)^(|w|+|g|) w (x) (g b_1) (x) [r]  (0 if the bar part is empty),
#     U_T = U + dR,  Hat = T_U + dR = U + dR + (dB (x) 1).
# Left reduction Hat => C(W): the pre-reduction U_T => C(W) with f(w (x) 1 (x) []) = w (else 0), g w = w (x) 1 (x) [], and
# h(w (x) g (x) [b]) = (-1)^|w| w (x) 1 (x) [g|b] for |g| > 0 (else 0), perturbed by dB (x) 1 with `special_bpl_2`.
# Right reduction Hat => B: the pre-reduction T_U => B with f(* (x) 1 (x) b) = b (terms with |w (x) g| = 0), g b = * (x) 1 (x) b and h = c (x) 1_B, where
# c = f_brown chi g_brown is the contraction of TP' through the contraction chi of the total space (chi(b, g) = (-1)^(n+1) (g :: items(b), unit),
# zero if g is the unit), perturbed by dR with `special_bpl_2`. The effective homology of W is  C(W) <= Hat => B  composed (bicone) with bar(E).
#
# Implementation: the graded modules are shared explicitly (`tensor_product(...; M)`, `bar_data`); the perturbed top of `special_bpl_2` is a
# new complex with the differential of `Hat`; nothing is mutated; the hypotheses of `special_bpl_2` are not checked, but the reduction
# identities are tested; the iteration refuses n < 1 and m < 2; the effective_equivalence is built when the space is, its parts are lazy
# as everywhere else.

"""
    classifying_space(K; effective = false) -> EMSpace

``K(\\pi, n + 1) = W``̄ ``K(\\pi, n)`` with its effective homology (`classifying_space_effective_homology`). Locally effective unless `effective` (see `classifying_space_set`).
"""
function classifying_space(K::EMSpace{H}; effective::Bool = false) where {H}
    grp = classifying_space_group(K.group; effective)
    C = simplicial_set_chain_complex(grp.set)
    return EMSpace{ClassifyingSimplex{H}}("W($(K.name))", K.pi, K.n + 1, grp, C, classifying_space_effective_homology(K, grp, C))
end

"""
    classifying_space_effective_homology(K, W, CW; maxiter = 1000) -> Equivalence

`C(W) <= (bicone) => bar(R)`, the effective homology of `W = classifying_space_group(K.group)` (`CW` its chain complex), composed from `classifying_space_left_equivalence`
and `bar(K.effective_equivalence)`.
"""
function classifying_space_effective_homology(K::EMSpace{H}, W::SimplicialGroup{ClassifyingSimplex{H}}, CW::ChainComplex; maxiter::Integer = 1000) where {H}
    bd = bar_data(K)
    left = classifying_space_left_equivalence(K, W, CW; maxiter)
    right = bar(K.effective_equivalence, bd.A; VB = bd.VB, maxiter)
    return compose(left, right)
end

"""
    classifying_space_left_equivalence(K, W, CW; maxiter = 1000) -> Equivalence

`C(W) <= Hat => B = bar(C(G))` (see the header).
"""
function classifying_space_left_equivalence(K::EMSpace{H}, W::SimplicialGroup{ClassifyingSimplex{H}}, CW::ChainComplex; maxiter::Integer = 1000) where {H}
    G = K.group; CG = K.chains
    bd = bar_data(K); A = bd.A; B = bd.B
    identity = G.set.base_point
    # the fibration W -> G and its Brown reduction
    pc = product_complexes(W.set, G.set; CX = CW, CY = CG, effective = false)
    fib = fibration(W.set, G, (m, gb) -> gb.items[1]; name = "simplicial_group_fibration($(K.name))")
    brown, δB = brown_reduction(fib, pc; maxiter)
    # U, T_U, dR, U_T on the same graded module
    M = tensor_graded_module(pc.TP, B; name = "(C(W)(x)C(G))(x)B")
    U = tensor_product(pc.TP, B; M)
    TU = tensor_product(brown.bottom_complex, B; M)
    TPM = pc.TP.graded_module
    id_identity = intern!(interner(CG.graded_module, 0), identity)
    id_null = intern!(interner(CW.graded_module, 0), W.set.base_point)
    id_empty = intern!(interner(B.graded_module, 0), BarWord(BarGenerator[]))
    dR = build_morphism(U, U, -1, function (n, id)
        t = generator(interner(M, n), id)
        p1 = Int(t.p); q2 = n - p1
        q2 == 0 && return zero_combination(n - 1)
        inner = generator(interner(TPM, p1), t.g1)
        abar = generator(interner(B.graded_module, q2), t.g2)
        b1 = abar.items[1]; e = Int(b1.degree); adeg = e - 1
        p11 = Int(inner.p); gdeg = p1 - p11
        sgn = isodd(p1) ? -1 : 1
        prod = apply_to_generator(A.aprd, gdeg + adeg, intern!(interner(A.tp.graded_module, gdeg + adeg), TensorGenerator(gdeg, inner.g2, b1.id)))
        bar_id = intern!(interner(B.graded_module, q2 - e), BarWord(abar.items[2:end]))
        ids = Int32[]; coefficients = Int[]
        for (cid, k) in terms(prod)
            inner_new = intern!(interner(TPM, p1 + adeg), TensorGenerator(p11, inner.g1, cid))
            push!(ids, intern!(interner(M, n - 1), TensorGenerator(p1 + adeg, inner_new, bar_id))); push!(coefficients, checked_mul(sgn, k))
        end
        return combination_from_terms(n - 1, ids, coefficients)
    end; strategy = :generator, name = "cs_hat_right_perturbation", origin = (:cs_hat_right_perturbation, K.name))
    UT = perturbed(U, dR)
    # left pre-reduction U_T => C(W)
    lf = build_morphism(UT, CW, 0, function (n, id)
        t = generator(interner(M, n), id)
        p1 = Int(t.p)
        n - p1 == 0 || return zero_combination(n)
        inner = generator(interner(TPM, p1), t.g1)
        p1 - Int(inner.p) == 0 || return zero_combination(n)
        return term_combination(n, inner.g1)
    end; strategy = :generator, name = "cs_pre_left_f")
    lg = build_morphism(CW, UT, 0, function (n, id)
        inner_id = intern!(interner(TPM, n), TensorGenerator(n, id, id_identity))
        return term_combination(n, intern!(interner(M, n), TensorGenerator(n, inner_id, id_empty)))
    end; strategy = :generator, name = "cs_pre_left_g")
    lh = build_morphism(UT, UT, 1, function (n, id)
        t = generator(interner(M, n), id)
        p1 = Int(t.p); q2 = n - p1
        inner = generator(interner(TPM, p1), t.g1)
        p11 = Int(inner.p); gdeg = p1 - p11
        gdeg == 0 && return zero_combination(n + 1)
        abar = generator(interner(B.graded_module, q2), t.g2)
        inner_new = intern!(interner(TPM, p11), TensorGenerator(p11, inner.g1, id_identity))
        bar_new = intern!(interner(B.graded_module, 1 + gdeg + q2), BarWord(vcat([BarGenerator(1 + gdeg, inner.g2)], abar.items)))
        return term_combination(n + 1, intern!(interner(M, n + 1), TensorGenerator(p11, inner_new, bar_new)), iseven(p11) ? 1 : -1)
    end; strategy = :generator, name = "cs_pre_left_h")
    pre_l = build_reduction(UT, CW, lf, lg, lh; name = "classifying_space_pre_left_equivalence_left_reduction", origin = (:cs_pre_left, K.name))
    dL = tensor_product(δB, identity_morphism(B); source = UT, target = UT)
    left_reduction = special_bpl_2(pre_l, dL; maxiter)
    # right pre-reduction T_U => B
    χ = build_morphism(brown.top_complex, brown.top_complex, 1, function (n, id)
        c = generator(interner(pc.CP.graded_module, n), id)
        c.degeneracy2 == mask(n) && return zero_combination(n + 1)
        items = vcat([AbstractSimplex{H}(c.degeneracy2, c.g2)], unnormalize_gbar(AbstractSimplex{ClassifyingSimplex{H}}(c.degeneracy1, c.g1), identity))
        newc = ProductSimplex{ClassifyingSimplex{H},H}(0, ClassifyingSimplex{H}(items), mask(n + 1), identity)
        return term_combination(n + 1, intern!(interner(pc.CP.graded_module, n + 1), newc), iseven(n) ? -1 : 1)
    end; strategy = :generator, name = "simplicial_group_cartesian_contraction")
    contr = compose(brown.f, compose(χ, brown.g))
    id_base_generator = intern!(interner(TPM, 0), TensorGenerator(0, id_null, id_identity))
    rf = build_morphism(TU, B, 0, function (n, id)
        t = generator(interner(M, n), id)
        return t.p == 0 ? term_combination(n, t.g2) : zero_combination(n)
    end; strategy = :generator, name = "cs_pre_right_f")
    rg = build_morphism(B, TU, 0, (n, id) -> term_combination(n, intern!(interner(M, n), TensorGenerator(0, id_base_generator, id))); strategy = :generator, name = "cs_pre_right_g")
    rh = tensor_product(contr, identity_morphism(B); source = TU, target = TU)
    pre_r = build_reduction(TU, B, rf, rg, rh; name = "classifying_space_pre_left_equivalence_right_reduction", origin = (:cs_pre_right, K.name))
    right_reduction = special_bpl_2(pre_r, dR; maxiter)
    return build_equivalence(left_reduction, right_reduction; name = "classifying_space_left_equivalence($(K.name))", origin = (:classifying_space_left_equivalence, K.name))
end

"""
    k_z(n) -> EMSpace
    k_z2(n) -> EMSpace
    k_zp(m, n) -> EMSpace

K(Z, n), ``K(\\mathbb{Z}/2, n)`` built on `k_z2_1` (``\\mathbb{RP}^{\\infty}``) and ``K(\\mathbb{Z}/m, n)`` built on the nerve of the cyclic group, ``n \\ge 1`` (``m \\ge 2``): `n = 1` is the
base space, ``K(\\pi, n + 1)`` = `classifying_space` of ``K(\\pi, n)``.
"""
function k_z(n::Integer)
    n >= 1 || throw(ArgumentError("k_z: n = $n should be positive"))
    return n == 1 ? k_z_1() : classifying_space(k_z(n - 1))
end
function k_z2(n::Integer)
    n >= 1 || throw(ArgumentError("k_z2: n = $n should be positive"))
    return n == 1 ? k_z2_1() : classifying_space(k_z2(n - 1))
end
function k_zp(m::Integer, n::Integer)
    (m >= 2 && n >= 1) || throw(ArgumentError("k_zp: m = $m, n = $n should satisfy m >= 2 and n >= 1"))
    return n == 1 ? k_zp_1(m) : classifying_space(k_zp(m, n - 1))
end
