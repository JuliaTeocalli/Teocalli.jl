# SPDX-License-Identifier: GPL-3.0-or-later
# The unreduced suspension of a chain complex: the degree shift with the sign -1, and its functoriality on morphisms, reductions and equivalences.
#
# (Sigma2 C)_n = C_{n-1} (the same generators, no base generator), with the differential `-d_C`, and Sigma2 m = -m (shifted) for a morphism, so that Sigma2 of a reduction (f, g, h) is
# (-f, -g, -h): f g = (-f)(-g), g f + d h + h d is unchanged. An identity morphism gives the identity (sign +1: the general formula would give -1, the identity of Sigma2 C
# only up to sign), and a trivial reduction gives the trivial reduction. Morphisms are `:generator` and memoised.

"""
    suspension2_complex(C) -> ChainComplex

`(Sigma2 C)_n = C_{n-1}` with the differential `-d_C` (zero on degree 1). The generators are those of `C`.
"""
function suspension2_complex(C::ChainComplex{G}; name::AbstractString = "S2($(C.name))") where {G}
    M = C.graded_module
    nb = M.basis === nothing ? nothing : (n -> collect(G, Teocalli.basis(M, n - 1)))
    S = graded_module(G; basis = nb, lt = M.lt, base_generator = nothing, maxdeg = M.maxdeg >= NO_MAXDEG ? NO_MAXDEG : M.maxdeg + 1, mindeg = max(M.mindeg + 1, 0), name = name)
    dfn = function (n, g)
        c = differential_of_generator(C, n - 1, intern!(interner(C, n - 1), g))
        return Tuple{G,Int}[(h, -k) for (h, k) in generator_terms(C, c)]
    end
    return chain_complex(S, dfn; maxdeg = C.maxdeg >= NO_MAXDEG ? NO_MAXDEG : min(C.maxdeg + 1, S.maxdeg), name = name)
end

"""
    suspension2_morphism(m, S, T) -> Morphism

`-m` shifted, from `S = suspension2_complex(m.source)` to `T = suspension2_complex(m.target)`; the identity and the zero morphism stay what they are.
"""
function suspension2_morphism(m::Morphism, S::ChainComplex, T::ChainComplex)
    is_zero_morphism(m) && return zero_morphism(S, T; degree = m.degree)
    (is_identity_morphism(m) && S.graded_module === T.graded_module) && return identity_morphism(S)
    d = m.degree
    rule = function (n, id)
        g = generator(interner(S.graded_module, n), id)
        c = apply_to_generator(m, n - 1, intern!(interner(m.source, n - 1), g))
        return make_combination(T, n + d, [(h, -k) for (h, k) in generator_terms(m.target, c)])
    end
    return build_morphism(S, T, d, rule; strategy = :generator, name = "S2($(m.name))", origin = (:suspension2_morphism, m))
end

"""
    suspension2_reduction(ρ; top_complex, bottom_complex) -> Reduction

The reduction `(-f, -g, -h)` between the unreduced suspensions; a trivial reduction gives the trivial reduction.
"""
function suspension2_reduction(ρ::Reduction; top_complex::Union{Nothing,ChainComplex} = nothing, bottom_complex::Union{Nothing,ChainComplex} = nothing)
    St = top_complex === nothing ? suspension2_complex(ρ.top_complex) : top_complex
    is_trivial_reduction(ρ) && return trivial_reduction(St)
    Sb = bottom_complex === nothing ? suspension2_complex(ρ.bottom_complex) : bottom_complex
    return build_reduction(St, Sb, suspension2_morphism(ρ.f, St, Sb), suspension2_morphism(ρ.g, Sb, St), suspension2_morphism(ρ.h, St, St); name = "S2($(ρ.name))", origin = (:suspension2_reduction, ρ))
end

"""
    suspension2_equivalence(E; left_complex, top_complex, right_complex) -> Equivalence

The unreduced suspension of an equivalence, each complex suspended once (pass the suspended complexes to reuse them).
"""
function suspension2_equivalence(E::Equivalence; left_complex::Union{Nothing,ChainComplex} = nothing, top_complex::Union{Nothing,ChainComplex} = nothing, right_complex::Union{Nothing,ChainComplex} = nothing)
    St = top_complex === nothing ? suspension2_complex(E.top_complex) : top_complex
    Sl = left_complex === nothing ? (E.left_complex === E.top_complex ? St : suspension2_complex(E.left_complex)) : left_complex
    Sr = right_complex === nothing ? (E.right_complex === E.top_complex ? St : suspension2_complex(E.right_complex)) : right_complex
    return build_equivalence(suspension2_reduction(E.left_reduction; top_complex = St, bottom_complex = Sl), suspension2_reduction(E.right_reduction; top_complex = St, bottom_complex = Sr); name = "S2($(E.name))", origin = (:suspension2_equivalence, E))
end
