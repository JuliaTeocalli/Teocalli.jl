# SPDX-License-Identifier: GPL-3.0-or-later
# The reduction of the cone of an inclusion A -> B onto the quotient C = B / A, given a section of the quotient map and a retraction.
#
# Data: `i: A -> B` and `rho: B -> A`, `j: B -> C` and `sigma: C -> B`, degree 0 (j sigma = 1 and j i = 0 are the caller's: `i` the inclusion of a sub-complex, `j` the quotient map, `sigma` a section, `rho` the
# retraction used by the homotopy). On the cone of `i` (con0 from B, con1 from A):
#     f (b + a) = j b,    g c = sigma c + con1 (-rho d_B sigma c),    h (b + a) = con1 (rho b)            (f: cone(i) -> C, g: C -> cone(i), h: cone(i) -> cone(i), degree +1)
# The cone can be passed (`top_complex`), since it has to be the very complex of the equivalences that use this reduction; the morphisms are `:generator`, memoised.

"""
    cone_quotient_reduction(A, i, rho, B, j, sigma, C; top_complex = cone(i)) -> Reduction

The reduction `cone(i) => C` with the `f`, `g` and `h` of the header.
"""
function cone_quotient_reduction(A::ChainComplex, i::Morphism, rho::Morphism, B::ChainComplex, j::Morphism, sigma::Morphism, C::ChainComplex; top_complex::ChainComplex = cone(i))
    check_cone("cone_quotient_reduction", top_complex)
    f = build_morphism(top_complex, C, 0, (n, id) -> begin
            g = generator(interner(top_complex.graded_module, n), id)
            g.tag == 0 ? apply_to_generator(j, n, g.id) : zero_combination(n)
        end; strategy = :generator, name = "aibjc_f", origin = (:aibjc_f,))
    g = build_morphism(C, top_complex, 0, (n, id) -> begin
            s = apply_to_generator(sigma, n, id)
            ts = con_terms(0, top_complex.graded_module, s)
            ds = differential_of_combination(B, s)
            rd = apply(rho, ds)                                  # in A_{n-1}: con1 of degree n
            return make_combination(top_complex, n, vcat(ts, [(t, -k) for (t, k) in con_terms(1, top_complex.graded_module, rd)]))
        end; strategy = :generator, name = "aibjc_g", origin = (:aibjc_g,))
    h = build_morphism(top_complex, top_complex, 1, (n, id) -> begin
            x = generator(interner(top_complex.graded_module, n), id)
            x.tag == 0 || return zero_combination(n + 1)
            return make_combination(top_complex, n + 1, con_terms(1, top_complex.graded_module, apply_to_generator(rho, n, x.id)))
        end; strategy = :generator, name = "aibjc_h", origin = (:aibjc_h,))
    return build_reduction(top_complex, C, f, g, h; name = "aibjc", origin = (:cone_quotient_reduction,))
end
