# SPDX-License-Identifier: GPL-3.0-or-later
# Cones of morphisms and the effective homology of a cone, built from equivalences of the two complexes.
#
# Conventions: for phi: C1 -> C0 of degree 0, cone_n = C0_n + C1_{n-1}; the generators are tagged con0 (from C0) and
# con1 (from C1), every con0 before every con1, and
#     d(con0 x) = con0 (d0 x),     d(con1 y) = con0 (phi y) - con1 (d1 y).
# `cone_diagonal_morphism(m0, m1)` sends con0 x to con0 (m0 x), con1 y to con1 (m1 y); `cone_triangle_morphism(m0, m1, p)` sends con0 x to
# con0 (m0 x) and con1 y to con0 (p y) + con1 (m1 y), p of degree deg m0 + 1.
# The effective homology of a cone: with equivalences E_i = (left_complex_i = C_i <= top_complex_i => right_complex_i) of C0 and C1, hphi = lg0 phi lf1 (top_complex1 -> top_complex0),
# ephi = rf0 hphi rg1 (right_complex1 -> right_complex0), hcone = cone(hphi), econe = cone(ephi), and
#     LF = diag(lf0, lf1), LG = diag(lg0, lg1), LH = diag(lh0, -lh1)                       (hcone => cone)
#     RF = tri(rf0, rf1; rf0 hphi rh1), RG = tri(rg0, rg1; -rh0 hphi rg1), RH = tri(rh0, -rh1; rh0 hphi rh1)     (hcone => econe).
#
# Further conventions: the module has `mindeg = min(C0.mindeg, C1.mindeg + 1)`, so that the cone of complexes with generators of degree -1 (the bicone top of an equivalence) keeps them
# (the basis is the union of the two); a generator is `ConeGenerator(tag, id)` with `id` the id of the component generator in its own complex;
# for effective components the order is the one above, for locally effective ones it is
# first appearance; the cone graded module depends only on C0 and C1, so cones of different morphisms between the same two
# complexes can share it (`cone(phi; M = ...)`) and their morphisms are comparable; `cone_equivalence` takes phi as an argument;
# the morphisms of the diagonal and triangle are `:generator`.

"A generator of a cone: `tag` 0 (from C0) or 1 (from C1), and the id of the generator in its complex."
struct ConeGenerator
    tag::Int8
    id::Int32
end
cone_lt(a::ConeGenerator, b::ConeGenerator) = (a.tag, a.id) < (b.tag, b.id)

"""
    cone_graded_module(C0, C1) -> GradedModule

The graded module `cone_n = C0_n + C1_{n-1}` (see the header). Effective iff both complexes are; maximum degree
`min(C0.maxdeg, C1.maxdeg + 1)`.
"""
function cone_graded_module(C0::ChainComplex, C1::ChainComplex; name::AbstractString = "")
    basis = if is_effective(C0) && is_effective(C1)
        n -> vcat(ConeGenerator[ConeGenerator(Int8(0), Int32(i)) for i in 1:generator_count(C0, n)],
                  ConeGenerator[ConeGenerator(Int8(1), Int32(j)) for j in 1:generator_count(C1, n - 1)])
    else
        nothing
    end
    return graded_module(ConeGenerator; basis = basis, lt = cone_lt, base_generator = nothing, maxdeg = min(C0.maxdeg, C1.maxdeg + 1), mindeg = min(C0.graded_module.mindeg, C1.graded_module.mindeg + 1), name = name)
end

con_terms(tag::Integer, M::GradedModule, c::Combination) = Tuple{ConeGenerator,Int}[(ConeGenerator(Int8(tag), Int32(i)), k) for (i, k) in terms(c)]

"""
    cone(φ; M = cone_graded_module(φ.target, φ.source)) -> ChainComplex

The cone of the degree-0 morphism `φ: C1 -> C0`, with the differential of the header. Pass `M` (the graded module of another cone
of a morphism between the same two complexes) to share generator ids with it.
"""
function cone(φ::Morphism; M::Union{Nothing,GradedModule} = nothing)
    φ.degree == 0 || throw(ArgumentError("cone: the morphism has degree $(φ.degree), expected 0"))
    C0, C1 = φ.target, φ.source
    M = M === nothing ? cone_graded_module(C0, C1; name = "cone($(φ.name))") : M
    M isa GradedModule{ConeGenerator} || throw(ArgumentError("cone: M is not a cone graded module"))
    dfn = function (n, g)
        if g.tag == 0
            return con_terms(0, M, differential_of_generator(C0, n, g.id))
        else
            y = Int(g.id)
            return vcat(con_terms(0, M, apply_to_generator(φ, n - 1, y)),
                        [(t, -k) for (t, k) in con_terms(1, M, differential_of_generator(C1, n - 1, y))])
        end
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = "cone($(φ.name))")
end

function check_cone(what::AbstractString, C::ChainComplex)
    C.graded_module isa GradedModule{ConeGenerator} || throw(ArgumentError("$what: $(C.name) is not a cone"))
    return nothing
end

"""
    cone_diagonal_morphism(source, target, m0, m1) -> Morphism

`con0 x -> con0 (m0 x)`, `con1 y -> con1 (m1 y)`, between cones; `m0` and `m1` have the same degree.
"""
function cone_diagonal_morphism(source::ChainComplex, target::ChainComplex, m0::Morphism, m1::Morphism)
    check_cone("cone_diagonal_morphism", source); check_cone("cone_diagonal_morphism", target)
    m0.degree == m1.degree || throw(ArgumentError("cone_diagonal_morphism: degrees $(m0.degree) and $(m1.degree) differ"))
    d = m0.degree
    rule = function (n, id)
        g = generator(interner(source.graded_module, n), id)
        if g.tag == 0
            return make_combination(target, n + d, con_terms(0, target.graded_module, apply_to_generator(m0, n, g.id)))
        else
            return make_combination(target, n + d, con_terms(1, target.graded_module, apply_to_generator(m1, n - 1, g.id)))
        end
    end
    return build_morphism(source, target, d, rule; strategy = :generator, name = "diag($(m0.name),$(m1.name))", origin = (:cone_diagonal_morphism, m0, m1))
end

"""
    cone_triangle_morphism(source, target, m0, m1, p) -> Morphism

`con0 x -> con0 (m0 x)`, `con1 y -> con0 (p y) + con1 (m1 y)`, between cones; `m0`, `m1` of degree `k`, `p` of degree `k + 1`.
"""
function cone_triangle_morphism(source::ChainComplex, target::ChainComplex, m0::Morphism, m1::Morphism, p::Morphism)
    check_cone("cone_triangle_morphism", source); check_cone("cone_triangle_morphism", target)
    m0.degree == m1.degree || throw(ArgumentError("cone_triangle_morphism: degrees $(m0.degree) and $(m1.degree) differ"))
    p.degree == m0.degree + 1 || throw(ArgumentError("cone_triangle_morphism: the degree of the third morphism is $(p.degree), expected $(m0.degree + 1)"))
    d = m0.degree
    rule = function (n, id)
        g = generator(interner(source.graded_module, n), id)
        if g.tag == 0
            return make_combination(target, n + d, con_terms(0, target.graded_module, apply_to_generator(m0, n, g.id)))
        else
            return make_combination(target, n + d, vcat(con_terms(0, target.graded_module, apply_to_generator(p, n - 1, g.id)), con_terms(1, target.graded_module, apply_to_generator(m1, n - 1, g.id))))
        end
    end
    return build_morphism(source, target, d, rule; strategy = :generator, name = "tri($(m0.name),$(m1.name);$(p.name))", origin = (:cone_triangle_morphism, m0, m1, p))
end

"""
    cone_equivalence(φ, E0, E1; cone = cone(φ)) -> Equivalence

The equivalence `cone(φ) <= hcone => econe` built from equivalences `E0`, `E1` of the target and the source of `φ` (the formulas
of the header; `E_i.left_complex` must have the graded module of the complex it stands for). `cone` is the complex `cone(φ)` the left
reduction goes to.
"""
function cone_equivalence(φ::Morphism, E0::Equivalence, E1::Equivalence; cone::ChainComplex = cone(φ))
    check_cone("cone_equivalence", cone)
    φ.degree == 0 || throw(ArgumentError("cone_equivalence: the morphism has degree $(φ.degree), expected 0"))
    (E0.left_complex.graded_module === φ.target.graded_module && E1.left_complex.graded_module === φ.source.graded_module) ||
        throw(ArgumentError("cone_equivalence: the left bottoms of the equivalences are not the target and the source of the morphism"))
    lf0, lg0, lh0, rf0, rg0, rh0 = E0.left_reduction.f, E0.left_reduction.g, E0.left_reduction.h, E0.right_reduction.f, E0.right_reduction.g, E0.right_reduction.h
    lf1, lg1, lh1, rf1, rg1, rh1 = E1.left_reduction.f, E1.left_reduction.g, E1.left_reduction.h, E1.right_reduction.f, E1.right_reduction.g, E1.right_reduction.h
    hphi = compose(lg0, compose(φ, lf1))
    ephi = compose(rf0, compose(hphi, rg1))
    hcone = Teocalli.cone(hphi)
    econe = Teocalli.cone(ephi)
    LF = cone_diagonal_morphism(hcone, cone, lf0, lf1)
    LG = cone_diagonal_morphism(cone, hcone, lg0, lg1)
    LH = cone_diagonal_morphism(hcone, hcone, lh0, n_morphism(-1, lh1))
    RF = cone_triangle_morphism(hcone, econe, rf0, rf1, compose(rf0, compose(hphi, rh1)))
    RG = cone_triangle_morphism(econe, hcone, rg0, rg1, n_morphism(-1, compose(rh0, compose(hphi, rg1))))
    RH = cone_triangle_morphism(hcone, hcone, rh0, n_morphism(-1, rh1), compose(rh0, compose(hphi, rh1)))
    return build_equivalence(build_reduction(hcone, cone, LF, LG, LH; name = "cone_effective_homology.l", origin = (:cone_equivalence, :left_reduction)),
                      build_reduction(hcone, econe, RF, RG, RH; name = "cone_effective_homology.r", origin = (:cone_equivalence, :right_reduction));
                      name = "cone_effective_homology($(cone.name))", origin = (:cone_equivalence, φ, E0, E1))
end
