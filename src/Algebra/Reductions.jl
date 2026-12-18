# SPDX-License-Identifier: GPL-3.0-or-later
# Reductions (f, g, h) and homotopy equivalences of chain complexes.
# Method: reductions and homotopy equivalences of effective homology; ref: Rubio and Sergeraert, "Constructive algebraic topology",
# Bull. Sci. Math. 126 (2002).
#
# Conventions: a reduction `top_complex => bottom_complex` ("top" onto "bottom") has f: top_complex -> bottom_complex and g: bottom_complex -> top_complex of degree 0 and
# h: top_complex -> top_complex of degree +1, with
#     f g = 1,   g f + d h + h d = 1,   f h = 0,   h g = 0,   h h = 0
# (equivalently `hd + dh = 1 - gf`), and f, g chain maps (d f = f d, d g = g d; checked by `reduction_failures` as `df=fd` and `dg=gd`).
# A homotopy equivalence `left_complex <= top_complex => right_complex` is a pair of reductions with the same top.
# Composition: `compose(m1, m2) = m1 o m2`, m2 applied first.
#
# There is no registry of reductions by `origin`; sources and targets are compared by graded module (`graded_module`), not by
# complex, because a perturbed complex shares the graded module of the original; nothing is changed in place.

"""
    Reduction

A reduction `top_complex => bottom_complex` with `f`, `g` of degree 0 and `h` of degree +1 (see the header of this file). `origin` names the
construction (`:build_reduction`, `:trivial_reduction`, `:compose`, `:basic_perturbation_lemma`, ...); the identities are *not* checked on
construction (use `reduction_failures`).
"""
struct Reduction{T<:ChainComplex,B<:ChainComplex}
    top_complex::T
    bottom_complex::B
    f::Morphism
    g::Morphism
    h::Morphism
    name::String
    origin::Tuple
end

"""
    build_reduction(top_complex, bottom_complex, f, g, h; name = "", origin = (:build_reduction,)) -> Reduction

Checks only the shapes: `f: top_complex -> bottom_complex`, `g: bottom_complex -> top_complex`, `h: top_complex -> top_complex`, of degrees 0, 0, +1 (on graded modules).
"""
function build_reduction(top_complex::ChainComplex, bottom_complex::ChainComplex, f::Morphism, g::Morphism, h::Morphism;
                    name::AbstractString = "", origin::Tuple = (:build_reduction,))
    (f.source.graded_module === top_complex.graded_module && f.target.graded_module === bottom_complex.graded_module) || throw(ArgumentError("build_reduction: f is not a morphism tcc -> bcc"))
    (g.source.graded_module === bottom_complex.graded_module && g.target.graded_module === top_complex.graded_module) || throw(ArgumentError("build_reduction: g is not a morphism bcc -> tcc"))
    (h.source.graded_module === top_complex.graded_module && h.target.graded_module === top_complex.graded_module) || throw(ArgumentError("build_reduction: h is not a morphism tcc -> tcc"))
    (f.degree == 0 && g.degree == 0 && h.degree == 1) || throw(ArgumentError("build_reduction: degrees of f, g, h are $((f.degree, g.degree, h.degree)), expected (0, 0, 1)"))
    return Reduction(top_complex, bottom_complex, f, g, h, String(name), origin)
end

"""
    trivial_reduction(C) -> Reduction

`C => C` with f = g = identity and h = 0.
"""
trivial_reduction(C::ChainComplex) =
    build_reduction(C, C, identity_morphism(C), identity_morphism(C), zero_morphism(C, C; degree = 1); name = "trivial($(C.name))", origin = (:trivial_reduction,))

is_trivial_reduction(ρ::Reduction) = ρ.origin[1] === :trivial_reduction

"""
    compose(bot::Reduction, top::Reduction) -> Reduction

The composite `top.top_complex => top.bottom_complex = bot.top_complex => bot.bottom_complex`: f = bf tf, g = tg bg, h = th + tg bh tf. A trivial operand returns the
other one. Throws `ArgumentError` unless `top.bottom_complex` and `bot.top_complex` have the same graded module.
"""
function compose(bot::Reduction, top::Reduction)
    is_trivial_reduction(bot) && return top
    is_trivial_reduction(top) && return bot
    top.bottom_complex.graded_module === bot.top_complex.graded_module || throw(ArgumentError("cmps of reductions: the bottom of the top reduction is not the top of the bottom one"))
    h = morphism_add(top.h, compose(top.g, compose(bot.h, top.f)))
    return build_reduction(top.top_complex, bot.bottom_complex, compose(bot.f, top.f), compose(top.g, bot.g), h;
                      name = "$(bot.name)∘$(top.name)", origin = (:compose, bot, top))
end

"""
    Equivalence

A homotopy equivalence `left_complex <= top_complex => right_complex`: the reductions `left_reduction: top_complex => left_complex` and `right_reduction: top_complex => right_complex` (the six morphisms
lf, lg, lh, rf, rg, rh are the fields of the two reductions).
"""
struct Equivalence{T<:ChainComplex,L<:ChainComplex,R<:ChainComplex}
    left_complex::L
    top_complex::T
    right_complex::R
    left_reduction::Reduction
    right_reduction::Reduction
    name::String
    origin::Tuple
end

"""
    build_equivalence(left_reduction, right_reduction; name = "", origin = (:build_equivalence,)) -> Equivalence

The equivalence of two reductions with the same top (compared by graded module).
"""
function build_equivalence(left_reduction::Reduction, right_reduction::Reduction; name::AbstractString = "", origin::Tuple = (:build_equivalence,))
    left_reduction.top_complex.graded_module === right_reduction.top_complex.graded_module || throw(ArgumentError("build_equivalence: the two reductions have different tops"))
    return Equivalence(left_reduction.bottom_complex, left_reduction.top_complex, right_reduction.bottom_complex, left_reduction, right_reduction, String(name), origin)
end

"""
    equivalence_of(ρ::Reduction) -> Equivalence

`ρ.top_complex <= ρ.top_complex => ρ.bottom_complex`, the left reduction trivial: how a complex carries the reduction onto its effective model.
"""
equivalence_of(ρ::Reduction) = build_equivalence(trivial_reduction(ρ.top_complex), ρ; name = ρ.name, origin = (:equivalence_of, ρ))

"""
    trivial_equivalence(C) -> Equivalence

`C <= C => C` with two trivial reductions.
"""
trivial_equivalence(C::ChainComplex) = build_equivalence(trivial_reduction(C), trivial_reduction(C); name = "trivial($(C.name))", origin = (:trivial_equivalence,))

"""
    perturbed(C, δ) -> ChainComplex

The complex on the graded module of `C` with differential `d + δ` (`δ` of degree -1 on that graded module). It has fresh memo
tables. `d'^2 = 0` is not checked here (see `check_dd`).
"""
function perturbed(C::ChainComplex, δ::Morphism)
    (δ.source.graded_module === C.graded_module && δ.target.graded_module === C.graded_module) || throw(ArgumentError("perturbed: the perturbation is not a morphism of the graded module of $(C.name)"))
    δ.degree == -1 || throw(ArgumentError("perturbed: the perturbation has degree $(δ.degree), expected -1"))
    dfn = function (n, g)
        id = intern!(interner(C.graded_module, n), g)
        return generator_terms(C.graded_module, add_combinations(differential_of_generator(C, n, id), apply_to_generator(δ, n, id)))
    end
    return chain_complex(C.graded_module, dfn; maxdeg = C.maxdeg, name = C.name * "+" * δ.name)
end

"""
    morphism_differences(m1, m2, n) -> Vector{Int}

The ids of the generators of degree `n` of the (effective) source on which `m1` and `m2` differ.
"""
morphism_differences(m1::Morphism, m2::Morphism, n::Integer) =
    [i for i in 1:generator_count(m1.source, n) if apply_to_generator(m1, n, i) != apply_to_generator(m2, n, i)]

"""
    reduction_failures(ρ, degrees; limit = 10) -> Vector{String}

The identities of `ρ` that fail on the generators of the given degrees, as messages starting with the name of the identity:
`fg`, `gf+dh+hd`, `hh`, `fh`, `hg`, `df=fd`, `dg=gd`. Empty means they all hold there. The complexes must be effective, and the
degrees at most `maxdeg - 2` (`h h` reaches degree `n + 2`). At most `limit` messages are returned. A locally effective top (or bottom)
has no list of generators: `top_gens(n)` (`bottom_gens(n)`) gives the generators of degree `n` to test instead.
"""
function reduction_failures(ρ::Reduction, degrees; limit::Int = 10, top_gens::Union{Nothing,Function} = nothing, bottom_gens::Union{Nothing,Function} = nothing)
    bad = String[]
    note(msg) = (length(bad) < limit && push!(bad, msg); nothing)
    T, B = ρ.top_complex, ρ.bottom_complex
    ids(C, gens, n) = gens === nothing ? (1:generator_count(C, n)) : Int32[intern!(interner(C, n), g) for g in gens(n)]
    for n in degrees
        for i in ids(B, bottom_gens, n)
            b = term_combination(n, i)
            gb = apply(ρ.g, b)
            apply(ρ.f, gb) == b || note("fg: f g != 1 on generator $i of degree $n of the bottom")
            iszero(apply(ρ.h, gb)) || note("hg: h g != 0 on generator $i of degree $n of the bottom")
            differential_of_combination(T, gb) == apply(ρ.g, differential_of_combination(B, b)) || note("dg=gd: d g != g d on generator $i of degree $n of the bottom")
        end
        for i in ids(T, top_gens, n)
            x = term_combination(n, i)
            fx = apply(ρ.f, x); hx = apply(ρ.h, x)
            lhs = add_combinations(add_combinations(apply(ρ.g, fx), differential_of_combination(T, hx)), apply(ρ.h, differential_of_combination(T, x)))
            lhs == x || note("gf+dh+hd: g f + d h + h d != 1 on generator $i of degree $n of the top")
            iszero(apply(ρ.h, hx)) || note("hh: h h != 0 on generator $i of degree $n of the top")
            iszero(apply(ρ.f, hx)) || note("fh: f h != 0 on generator $i of degree $n of the top")
            differential_of_combination(B, fx) == apply(ρ.f, differential_of_combination(T, x)) || note("df=fd: d f != f d on generator $i of degree $n of the top")
        end
    end
    return bad
end

"The failures of both reductions of an equivalence (messages prefixed `left:` and `right:`)."
equivalence_failures(E::Equivalence, degrees; limit::Int = 10, top_gens = nothing, left_gens = nothing, right_gens = nothing) =
    vcat(["left: " * m for m in reduction_failures(E.left_reduction, degrees; limit, top_gens, bottom_gens = left_gens)],
         ["right: " * m for m in reduction_failures(E.right_reduction, degrees; limit, top_gens, bottom_gens = right_gens)])
