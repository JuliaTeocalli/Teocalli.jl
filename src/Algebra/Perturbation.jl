# SPDX-License-Identifier: GPL-3.0-or-later
# The basic and easy perturbation lemmas for reductions, and perturbation of equivalences.
# Method: basic perturbation lemma; ref: Brown, "The twisted Eilenberg-Zilber theorem" (1965); Rubio and Sergeraert,
# "Constructive algebraic topology", Bull. Sci. Math. 126 (2002).
#
# Conventions. For a reduction (f, g, h): top_complex => bottom_complex and a top perturbation delta (degree -1, so that d + delta is a
# differential; not checked) with h delta locally nilpotent:
#     sigma = sum_{k >= 0} (-h delta)^k         (iterate x, -(h delta) x, ... until it is zero)
#     f' = f (1 - delta sigma h),  g' = sigma g,  h' = sigma h,  bottom perturbation  delta_B = f delta g' = f delta sigma g,
#     new top d + delta, new bottom d_B + delta_B
# and, for a bottom perturbation delta_B, the easy lemma: f, g, h unchanged (retargeted), top perturbation delta = g delta_B f.
# The series is cut off by local nilpotency: a generator whose series has more than `maxiter` non-zero terms raises
# `PerturbationSeriesError`.
#
# Further conventions: (1) the series has a bound and raises an error past it, rather than looping when h delta is not locally nilpotent;
# (2) no shortcut for h = 0: the general formulas give a reduction onto the perturbed bottom; no shortcut for a trivial reduction in
# the easy lemma (the formulas give the same); (3) `perturb` raises when a perturbation could belong to the top or the bottom (same
# graded module); (4) nothing is changed in place: `change_source_target` builds a new morphism with a fresh memo, and no argument is
# modified; (5) (d + delta)^2 = 0 is never assumed silently: `check_dd` on the new complexes does the check.

"Thrown when the series of the basic perturbation lemma has more than `maxiter` non-zero terms on a generator."
struct PerturbationSeriesError <: Exception
    degree::Int
    id::Int
    maxiter::Int
end
Base.showerror(io::IO, e::PerturbationSeriesError) =
    print(io, "PerturbationSeriesError: the series sum (-h delta)^k on generator ", e.id, " of degree ", e.degree, " has more than ", e.maxiter,
          " non-zero terms: h delta is not nilpotent there, or the bound is too small")

"""
    bpl_sigma(h, δ; maxiter = 1000) -> Morphism

`σ = Σ_{k>=0} (-h δ)^k` as a `:generator` morphism of degree 0 (memoised per generator), with at most `maxiter` non-zero terms per generator.
"""
# the lengths of the series, for the profiler: (sigma id, term k) => [series that reached term k, their terms in all, the longest]
const SIGMA_STATS = Dict{Tuple{Int,Int},Vector{Int}}()
const SIGMA_INFO = Dict{Int,String}()
const SIGMA_SERIAL = Ref(0)

function bpl_sigma(h::Morphism, δ::Morphism; maxiter::Integer = 1000)
    hd = compose(h, δ)
    sid = (SIGMA_SERIAL[] += 1)
    WATCH_ENABLED[] && (SIGMA_INFO[sid] = "$(h.source.name) (h: $(first(h.name, 30)), delta: $(first(δ.name, 30)))")
    rule = function (n, id)
        rslt = zero_combination(n); it = term_combination(n, id); k = 0
        while !iszero(it)
            check_budget("the perturbation series")
            k > maxiter && throw(PerturbationSeriesError(n, Int(id), Int(maxiter)))
            rslt = add_combinations(rslt, it)
            if WATCH_ENABLED[]
                v = get!(() -> zeros(Int, 3), SIGMA_STATS, (sid, k)); v[1] += 1; v[2] += length(it.ids); v[3] = max(v[3], length(it.ids))
                pt, ps = CUR_TERM[], CUR_SIGMA[]
                CUR_TERM[] = k; CUR_SIGMA[] = sid
                nxt = apply(hd, it)
                CUR_TERM[] = pt; CUR_SIGMA[] = ps
            else
                nxt = apply(hd, it)
            end
            it = negate_combination(nxt)
            k += 1
        end
        return rslt
    end
    return build_morphism(h.source, h.source, 0, rule; strategy = :generator, name = "σ", origin = (:bpl_sigma, h, δ))
end

function check_perturbation(what::AbstractString, δ::Morphism, C::ChainComplex)
    (δ.source.graded_module === C.graded_module && δ.target.graded_module === C.graded_module) || throw(ArgumentError("$what: the perturbation is not a morphism of the graded module of $(C.name)"))
    δ.degree == -1 || throw(ArgumentError("$what: the perturbation has degree $(δ.degree), expected -1"))
    return nothing
end

"""
    basic_perturbation(ρ, δ; maxiter = 1000) -> (Reduction, Morphism)

The reduction `top_complex' => bottom_complex'` obtained from `ρ` and the top perturbation `δ`, and the bottom perturbation `δ_B = f δ σ g`
(`top_complex' = top_complex + δ`, `bottom_complex' = bottom_complex + δ_B`). See the header of this file.
"""
function basic_perturbation(ρ::Reduction, δ::Morphism; maxiter::Integer = 1000)
    check_perturbation("basic_perturbation", δ, ρ.top_complex)
    is_zero_morphism(δ) && return ρ, zero_morphism(ρ.bottom_complex; degree = -1)
    σ = bpl_sigma(ρ.h, δ; maxiter)
    corr = morphism_subtract(identity_morphism(ρ.top_complex), compose(δ, compose(σ, ρ.h)))
    new_f = compose(ρ.f, corr)
    new_g = compose(σ, ρ.g)
    new_h = compose(σ, ρ.h)
    bottom = compose(ρ.f, compose(δ, new_g))
    new_top_complex = perturbed(ρ.top_complex, δ); new_bottom_complex = perturbed(ρ.bottom_complex, bottom)
    r = build_reduction(new_top_complex, new_bottom_complex, change_source_target(new_f, new_top_complex, new_bottom_complex), change_source_target(new_g, new_bottom_complex, new_top_complex),
                   change_source_target(new_h, new_top_complex, new_top_complex); name = "bpl($(ρ.name))", origin = (:basic_perturbation_lemma, ρ, δ))
    return r, bottom
end

"""
    easy_perturbation(ρ, δ_B) -> (Reduction, Morphism)

The reduction `top_complex' => bottom_complex'` for a bottom perturbation `δ_B`, and the top perturbation `δ = g δ_B f` (f, g, h unchanged).
"""
function easy_perturbation(ρ::Reduction, δB::Morphism)
    check_perturbation("easy_perturbation", δB, ρ.bottom_complex)
    is_zero_morphism(δB) && return ρ, zero_morphism(ρ.top_complex; degree = -1)
    top = compose(ρ.g, compose(δB, ρ.f))
    new_bottom_complex = perturbed(ρ.bottom_complex, δB); new_top_complex = perturbed(ρ.top_complex, top)
    r = build_reduction(new_top_complex, new_bottom_complex, change_source_target(ρ.f, new_top_complex, new_bottom_complex), change_source_target(ρ.g, new_bottom_complex, new_top_complex),
                   change_source_target(ρ.h, new_top_complex, new_top_complex); name = "easy($(ρ.name))", origin = (:easy_perturbation_lemma, ρ, δB))
    return r, top
end

"""
    perturb(ρ, δ; maxiter = 1000) -> (Reduction, Morphism)

The basic lemma if `δ` is a perturbation of the top, the easy lemma if it is one of the bottom (decided by the graded module of its
source). Throws `ArgumentError` if top and bottom share the graded module, or if `δ` belongs to neither.
"""
function perturb(ρ::Reduction, δ::Morphism; maxiter::Integer = 1000)
    ρ.top_complex.graded_module === ρ.bottom_complex.graded_module && throw(ArgumentError("perturb: top and bottom share their graded module: call basic_perturbation or easy_perturbation"))
    δ.source.graded_module === ρ.top_complex.graded_module && return basic_perturbation(ρ, δ; maxiter)
    δ.source.graded_module === ρ.bottom_complex.graded_module && return easy_perturbation(ρ, δ)
    throw(ArgumentError("perturb: the perturbation belongs neither to the top nor to the bottom of the reduction"))
end

"""
    special_bpl(ρ, δ; maxiter = 1000) -> Reduction

f' = f (1 - δ σ h), g' = g, h' = σ h on `top_complex + δ`, with the bottom unchanged. A reduction only if the bottom perturbation
`f δ σ g` vanishes (not checked). `ρ` is not changed.
"""
function special_bpl(ρ::Reduction, δ::Morphism; maxiter::Integer = 1000)
    check_perturbation("special_bpl", δ, ρ.top_complex)
    is_zero_morphism(δ) && return ρ
    σ = bpl_sigma(ρ.h, δ; maxiter)
    new_f = compose(ρ.f, morphism_subtract(identity_morphism(ρ.top_complex), compose(δ, compose(σ, ρ.h))))
    new_h = compose(σ, ρ.h)
    new_top_complex = perturbed(ρ.top_complex, δ)
    return build_reduction(new_top_complex, ρ.bottom_complex, change_source_target(new_f, new_top_complex, ρ.bottom_complex), change_source_target(ρ.g, ρ.bottom_complex, new_top_complex),
                      change_source_target(new_h, new_top_complex, new_top_complex); name = "special_bpl($(ρ.name))", origin = (:special_bpl, ρ, δ))
end

"""
    special_bpl_2(ρ, δ; maxiter = 1000) -> Reduction

f' = f, g' = σ g, h' = σ h on `top_complex + δ`, with the bottom unchanged (the dual special case; assumptions not checked).
"""
function special_bpl_2(ρ::Reduction, δ::Morphism; maxiter::Integer = 1000)
    check_perturbation("special_bpl_2", δ, ρ.top_complex)
    is_zero_morphism(δ) && return ρ
    σ = bpl_sigma(ρ.h, δ; maxiter)
    new_g = compose(σ, ρ.g); new_h = compose(σ, ρ.h)
    new_top_complex = perturbed(ρ.top_complex, δ)
    return build_reduction(new_top_complex, ρ.bottom_complex, change_source_target(ρ.f, new_top_complex, ρ.bottom_complex), change_source_target(new_g, ρ.bottom_complex, new_top_complex),
                      change_source_target(new_h, new_top_complex, new_top_complex); name = "special_bpl_2($(ρ.name))", origin = (:special_bpl_2, ρ, δ))
end

"""
    perturb(E::Equivalence, δ_L; maxiter = 1000) -> Equivalence

A perturbation `δ_L` of the left bottom `left_complex`: the easy lemma on the left reduction gives the top perturbation, the basic lemma
on the right reduction with it. (The right top is rebuilt on the same graded module, so the two new tops are equal complexes.)
"""
function perturb(E::Equivalence, δL::Morphism; maxiter::Integer = 1000)
    l, top = easy_perturbation(E.left_reduction, δL)
    r, _ = basic_perturbation(E.right_reduction, top; maxiter)
    return build_equivalence(l, r; name = "perturbed($(E.name))", origin = (:perturb_equivalence, E, δL))
end
