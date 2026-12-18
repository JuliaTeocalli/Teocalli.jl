# SPDX-License-Identifier: GPL-3.0-or-later
# Bicones of two reductions with the same bottom, and composition of homotopy equivalences through the bicone.
#
# Conventions: for reductions rho1: B => C and rho2: D => C with the same bottom C (f1, f2 their f),
#     bicone_n = B_n + C_{n+1} + D_n,    d(b, c, d) = (d_B b,  f1 b + f2 d - d_C c,  d_D d),
# generators ordered by tag B < C < D, then by id; so the bicone has generators of degree -1 (the C_0 part): `mindeg = -1`.
# Composition of A <= B => C and C <= D => E (equivalence1, equivalence2), with (f_i, g_i, h_i) = (lf, lg, lh) of equivalence1 for i = 1, (rf, rg, rh) of
# equivalence1 for i = 2, (lf, lg, lh) of equivalence2 for i = 3 and (rf, rg, rh) of equivalence2 for i = 4, on the bicone of (right_reduction equivalence1, left_reduction equivalence2):
#     lf(b, c, d) = f1 b                       lg a = (g1 a, 0, - g3 f2 g1 a)
#     lh(b, c, d) = (h1 b, 0, g3 c + h3 d - g3 f2 h1 b)
#     rf(b, c, d) = f4 d                       rg e = (- g2 f3 g4 e, 0, g4 e)
#     rh(b, c, d) = (g2 c + h2 b - g2 f3 h4 d, 0, h4 d)
#
# Further conventions: `BiconeGenerator(tag, id)` with the id in the component complex; the six morphisms are `:generator` morphisms;
# no `:undefined` base_generator; there is no shortcut for a trivial second equivalence (the composite is always built on the bicone);
# the two reductions of a bicone must share the graded module of C.

"A generator of a bicone: `tag` 0 (from B), 1 (from C, one degree up) or 2 (from D), and the id of the generator in its complex."
struct BiconeGenerator
    tag::Int8
    id::Int32
end
bicone_lt(a::BiconeGenerator, b::BiconeGenerator) = (a.tag, a.id) < (b.tag, b.id)

bic_terms(tag::Integer, c::Combination) = Tuple{BiconeGenerator,Int}[(BiconeGenerator(Int8(tag), Int32(i)), k) for (i, k) in terms(c)]

function bicone_graded_module(B::ChainComplex, C::ChainComplex, D::ChainComplex; name::AbstractString = "")
    basis = if is_effective(B) && is_effective(C) && is_effective(D)
        n -> vcat(BiconeGenerator[BiconeGenerator(Int8(0), Int32(i)) for i in 1:generator_count(B, n)],
                  BiconeGenerator[BiconeGenerator(Int8(1), Int32(i)) for i in 1:generator_count(C, n + 1)],
                  BiconeGenerator[BiconeGenerator(Int8(2), Int32(i)) for i in 1:generator_count(D, n)])
    else
        nothing
    end
    return graded_module(BiconeGenerator; basis = basis, lt = bicone_lt, maxdeg = min(B.maxdeg, C.maxdeg - 1, D.maxdeg),
                         mindeg = min(B.graded_module.mindeg, C.graded_module.mindeg - 1, D.graded_module.mindeg), name = name)
end

"""
    bicone(ρ1, ρ2) -> ChainComplex

The bicone of `ρ1: B => C` and `ρ2: D => C` (the header gives the differential). Both bottoms must have the same graded module.
"""
function bicone(ρ1::Reduction, ρ2::Reduction)
    ρ1.bottom_complex.graded_module === ρ2.bottom_complex.graded_module || throw(ArgumentError("bicone: the two reductions have different bottoms"))
    B, C, D = ρ1.top_complex, ρ1.bottom_complex, ρ2.top_complex
    f1, f2 = ρ1.f, ρ2.f
    M = bicone_graded_module(B, C, D; name = "bicone($(ρ1.name),$(ρ2.name))")
    dfn = function (n, g)
        if g.tag == 0
            return vcat(bic_terms(0, differential_of_generator(B, n, g.id)), bic_terms(1, apply_to_generator(f1, n, g.id)))
        elseif g.tag == 1
            return [(t, -k) for (t, k) in bic_terms(1, differential_of_generator(C, n + 1, g.id))]
        else
            return vcat(bic_terms(2, differential_of_generator(D, n, g.id)), bic_terms(1, apply_to_generator(f2, n, g.id)))
        end
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = M.name)
end

# the parts of a combination of degree n of a bicone: B (degree n), C (degree n + 1), D (degree n)
function bicone_split(bic::ChainComplex, c::Combination)
    n = c.degree
    I = interner(bic.graded_module, n)
    ib = Int32[]; vb = Int[]; ic = Int32[]; vc = Int[]; id = Int32[]; vd = Int[]
    for (i, k) in terms(c)
        g = generator(I, i)
        if g.tag == 0
            push!(ib, g.id); push!(vb, k)
        elseif g.tag == 1
            push!(ic, g.id); push!(vc, k)
        else
            push!(id, g.id); push!(vd, k)
        end
    end
    return Combination(n, ib, vb), Combination(n + 1, ic, vc), Combination(n, id, vd)
end

# the combination of degree n of a bicone with parts cb (degree n), cc (degree n + 1), cd (degree n)
function bicone_join(bic::ChainComplex, n::Integer, cb::Combination, cc::Combination, cd::Combination)
    return make_combination(bic, n, vcat(bic_terms(0, cb), bic_terms(1, cc), bic_terms(2, cd)))
end

# a `:generator` morphism that extends `f` (a function of combinations) linearly
apply_to_combination(source, target, degree::Integer, f; name::AbstractString = "", origin::Tuple = (:apply_to_combination,)) =
    build_morphism(source, target, degree, (n, id) -> f(term_combination(n, id)); strategy = :generator, name = name, origin = origin)

"""
    compose(h1::Equivalence, h2::Equivalence) -> Equivalence

The composite `A <= bicone => E` of `A <= B => C` and `C <= D => E` (formulas in the header). Throws `ArgumentError` unless the right
bottom of `h1` and the left bottom of `h2` have the same graded module.
"""
function compose(h1::Equivalence, h2::Equivalence)
    h1.right_complex.graded_module === h2.left_complex.graded_module || throw(ArgumentError("cmps of equivalences: the right bottom of the first and the left bottom of the second differ"))
    A, E = h1.left_complex, h2.right_complex
    f1, g1, h1h = h1.left_reduction.f, h1.left_reduction.g, h1.left_reduction.h
    f2, g2, h2h = h1.right_reduction.f, h1.right_reduction.g, h1.right_reduction.h
    f3, g3, h3 = h2.left_reduction.f, h2.left_reduction.g, h2.left_reduction.h
    f4, g4, h4 = h2.right_reduction.f, h2.right_reduction.g, h2.right_reduction.h
    bic = bicone(h1.right_reduction, h2.left_reduction)
    zc(n) = zero_combination(n)
    lf = apply_to_combination(bic, A, 0, c -> apply(f1, bicone_split(bic, c)[1]); name = "lf")
    lg = apply_to_combination(A, bic, 0, c -> begin
            cb = apply(g1, c)
            cd = apply(g3, apply(f2, negate_combination(cb)))
            bicone_join(bic, c.degree, cb, zc(c.degree + 1), cd)
        end; name = "lg")
    lh = apply_to_combination(bic, bic, 1, c -> begin
            cb, cc, cd = bicone_split(bic, c)
            hb = apply(h1h, cb)
            d1 = apply(g3, apply(f2, hb))
            d2 = apply(g3, cc)
            d3 = apply(h3, cd)
            bicone_join(bic, c.degree + 1, hb, zc(c.degree + 2), subtract_combinations(add_combinations(d2, d3), d1))
        end; name = "lh")
    rf = apply_to_combination(bic, E, 0, c -> apply(f4, bicone_split(bic, c)[3]); name = "rf")
    rg = apply_to_combination(E, bic, 0, c -> begin
            cd = apply(g4, c)
            cb = apply(g2, apply(f3, negate_combination(cd)))
            bicone_join(bic, c.degree, cb, zc(c.degree + 1), cd)
        end; name = "rg")
    rh = apply_to_combination(bic, bic, 1, c -> begin
            cb, cc, cd = bicone_split(bic, c)
            hd = apply(h4, cd)
            b1 = apply(g2, apply(f3, hd))
            b2 = apply(g2, cc)
            b3 = apply(h2h, cb)
            bicone_join(bic, c.degree + 1, subtract_combinations(add_combinations(b2, b3), b1), zc(c.degree + 2), hd)
        end; name = "rh")
    return build_equivalence(build_reduction(bic, A, lf, lg, lh; name = "cmps.l", origin = (:compose_equivalences, :left_reduction)),
                      build_reduction(bic, E, rf, rg, rh; name = "cmps.r", origin = (:compose_equivalences, :right_reduction));
                      name = "cmps($(h1.name),$(h2.name))", origin = (:compose_equivalences, h1, h2))
end
