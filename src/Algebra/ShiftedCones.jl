# SPDX-License-Identifier: GPL-3.0-or-later
# The cone with the other grading: cone2_n = C0_{n+1} + C1_n, its morphisms and its effective homology.
#
# For phi: C1 -> C0 of degree 0 the generators are `con0 x` (x in C0_{n+1}, degree n) and `con1 y` (y in C1_n, degree n), with
#     d(con0 x) = con0 (d0 x),     d(con1 y) = con0 (phi y) - con1 (d1 y)
# (the formulas of the cone, Cones.jl, on `cone_{n+1}`). It is the cone of the standard cone regraded by one: `cone2_n` is `cone_{n+1}`; the effective homology is that of `cone_equivalence` with the
# `cone2` morphisms. The generators of degree -1 are the `con0 x` with x in C0_0 (the module has `mindeg` -1, where the differential is zero).
# The other conventions are those of Cones.jl (generators `ConeGenerator(tag, id)`, the morphisms `:generator`, the equivalence takes the equivalences of the two complexes as arguments).

"""
    cone2_graded_module(C0, C1) -> GradedModule

The graded module `cone2_n = C0_{n+1} + C1_n`, every `con0` before every `con1`. Effective iff both complexes are.
"""
function cone2_graded_module(C0::ChainComplex, C1::ChainComplex; name::AbstractString = "")
    basis = if is_effective(C0) && is_effective(C1)
        n -> vcat(ConeGenerator[ConeGenerator(Int8(0), Int32(i)) for i in 1:generator_count(C0, n + 1)], ConeGenerator[ConeGenerator(Int8(1), Int32(j)) for j in 1:generator_count(C1, n)])
    else
        nothing
    end
    mx = min(C0.maxdeg - 1, C1.maxdeg)
    return graded_module(ConeGenerator; basis = basis, lt = cone_lt, base_generator = nothing, maxdeg = mx, mindeg = min(C0.graded_module.mindeg - 1, C1.graded_module.mindeg), name = isempty(name) ? "cone2" : String(name))
end

"""
    cone2(φ; M) -> ChainComplex

The cone `cone2_n = C0_{n+1} + C1_n` of the degree 0 morphism `φ: C1 -> C0` (see the header).
"""
function cone2(φ::Morphism; M::Union{Nothing,GradedModule} = nothing)
    φ.degree == 0 || throw(ArgumentError("cone2: the morphism has degree $(φ.degree), expected 0"))
    C0, C1 = φ.target, φ.source
    M = M === nothing ? cone2_graded_module(C0, C1; name = "cone2($(φ.name))") : M
    M isa GradedModule{ConeGenerator} || throw(ArgumentError("cone2: M is not a cone graded module"))
    dfn = function (n, g)
        if g.tag == 0
            return con_terms(0, M, differential_of_generator(C0, n + 1, g.id))
        else
            y = Int(g.id)
            return vcat(con_terms(0, M, apply_to_generator(φ, n, y)), [(t, -k) for (t, k) in con_terms(1, M, differential_of_generator(C1, n, y))])
        end
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = "cone2($(φ.name))")
end

"""
    shifted_cone_diagonal_morphism(source, target, m0, m1) -> Morphism

`con0 x -> con0 (m0 x)`, `con1 y -> con1 (m1 y)` between `cone2`s.
"""
function shifted_cone_diagonal_morphism(source::ChainComplex, target::ChainComplex, m0::Morphism, m1::Morphism)
    check_cone("shifted_cone_diagonal_morphism", source); check_cone("shifted_cone_diagonal_morphism", target)
    m0.degree == m1.degree || throw(ArgumentError("shifted_cone_diagonal_morphism: degrees $(m0.degree) and $(m1.degree) differ"))
    d = m0.degree
    rule = function (n, id)
        g = generator(interner(source.graded_module, n), id)
        return g.tag == 0 ? make_combination(target, n + d, con_terms(0, target.graded_module, apply_to_generator(m0, n + 1, g.id))) :
                            make_combination(target, n + d, con_terms(1, target.graded_module, apply_to_generator(m1, n, g.id)))
    end
    return build_morphism(source, target, d, rule; strategy = :generator, name = "diag2($(m0.name),$(m1.name))", origin = (:shifted_cone_diagonal_morphism, m0, m1))
end

"""
    shifted_cone_triangle_morphism(source, target, m0, m1, p) -> Morphism

`con0 x -> con0 (m0 x)`, `con1 y -> con0 (p y) + con1 (m1 y)` between `cone2`s; `p` has degree `k + 1`.
"""
function shifted_cone_triangle_morphism(source::ChainComplex, target::ChainComplex, m0::Morphism, m1::Morphism, p::Morphism)
    check_cone("shifted_cone_triangle_morphism", source); check_cone("shifted_cone_triangle_morphism", target)
    m0.degree == m1.degree || throw(ArgumentError("shifted_cone_triangle_morphism: degrees $(m0.degree) and $(m1.degree) differ"))
    p.degree == m0.degree + 1 || throw(ArgumentError("shifted_cone_triangle_morphism: the degree of the third morphism is $(p.degree), expected $(m0.degree + 1)"))
    d = m0.degree
    rule = function (n, id)
        g = generator(interner(source.graded_module, n), id)
        if g.tag == 0
            return make_combination(target, n + d, con_terms(0, target.graded_module, apply_to_generator(m0, n + 1, g.id)))
        else
            return make_combination(target, n + d, vcat(con_terms(0, target.graded_module, apply_to_generator(p, n, g.id)), con_terms(1, target.graded_module, apply_to_generator(m1, n, g.id))))
        end
    end
    return build_morphism(source, target, d, rule; strategy = :generator, name = "tri2($(m0.name),$(m1.name);$(p.name))", origin = (:shifted_cone_triangle_morphism, m0, m1, p))
end

"""
    cone2_equivalence(φ, E0, E1; cone = cone2(φ)) -> Equivalence

The equivalence `cone2(φ) <= hcone => econe` of the formulas of `cone_equivalence` with the `cone2` morphisms.
"""
function cone2_equivalence(φ::Morphism, E0::Equivalence, E1::Equivalence; cone::ChainComplex = cone2(φ))
    check_cone("cone2_equivalence", cone)
    φ.degree == 0 || throw(ArgumentError("cone2_equivalence: the morphism has degree $(φ.degree), expected 0"))
    (E0.left_complex.graded_module === φ.target.graded_module && E1.left_complex.graded_module === φ.source.graded_module) ||
        throw(ArgumentError("cone2_equivalence: the left bottoms of the equivalences are not the target and the source of the morphism"))
    lf0, lg0, lh0, rf0, rg0, rh0 = E0.left_reduction.f, E0.left_reduction.g, E0.left_reduction.h, E0.right_reduction.f, E0.right_reduction.g, E0.right_reduction.h
    lf1, lg1, lh1, rf1, rg1, rh1 = E1.left_reduction.f, E1.left_reduction.g, E1.left_reduction.h, E1.right_reduction.f, E1.right_reduction.g, E1.right_reduction.h
    hphi = compose(lg0, compose(φ, lf1))
    ephi = compose(rf0, compose(hphi, rg1))
    hcone = cone2(hphi)
    econe = cone2(ephi)
    LF = shifted_cone_diagonal_morphism(hcone, cone, lf0, lf1)
    LG = shifted_cone_diagonal_morphism(cone, hcone, lg0, lg1)
    LH = shifted_cone_diagonal_morphism(hcone, hcone, lh0, n_morphism(-1, lh1))
    RF = shifted_cone_triangle_morphism(hcone, econe, rf0, rf1, compose(rf0, compose(hphi, rh1)))
    RG = shifted_cone_triangle_morphism(econe, hcone, rg0, rg1, n_morphism(-1, compose(rh0, compose(hphi, rg1))))
    RH = shifted_cone_triangle_morphism(hcone, hcone, rh0, n_morphism(-1, rh1), compose(rh0, compose(hphi, rh1)))
    return build_equivalence(build_reduction(hcone, cone, LF, LG, LH; name = "cone2_effective_homology.l", origin = (:cone2_equivalence, :left_reduction)),
                      build_reduction(hcone, econe, RF, RG, RH; name = "cone2_effective_homology.r", origin = (:cone2_equivalence, :right_reduction));
                      name = "cone2_effective_homology($(cone.name))", origin = (:cone2_equivalence, φ, E0, E1))
end
