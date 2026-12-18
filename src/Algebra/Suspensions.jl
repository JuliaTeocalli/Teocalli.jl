# SPDX-License-Identifier: GPL-3.0-or-later
# Suspension of chain complexes, morphisms, reductions, equivalences and coalgebras.
#
# The reduced suspension of a chain complex C with C_0 = Z (one generator): `Sigma C` has the single generator `s` in degree 0,
# no generator in degree 1, and the generators of C_{n-1} in degree n >= 2, with the differential of C (no sign):
#     (Sigma C)_n = C_{n-1} (n >= 2), d_Sigma = d_C, d_Sigma = 0 in degrees <= 1.
# A morphism m of degree k becomes Sigma m, the same map on the generators of degree >= 2, and s -> s when k = 0, s -> 0 else.
# On a coalgebra the coproduct of the suspension is primitive on the generators of degree >= 2 and s -> s (x) s.
#
# Further conventions: (1) a generator of Sigma C is `S_BASE_GENERATOR` (a value of the singleton type `SBase`) or a generator of C, so the type is
# `Union{SBase,G}`; (2) a complex whose differential does not vanish on degree 1 is refused with an
# ArgumentError, when the differential of a generator of degree 2 of the suspension is asked for: the terms of C_0 would land in the
# empty degree 1 of the suspension, and the result would not be a chain complex; the same holds for a morphism that sends a
# generator of degree 1 to degree 0 (Sigma m has no degree 0 part), which is refused when the image is not zero; (3) there is no registry, so a
# suspension of a morphism, a reduction or an equivalence is given the suspended complexes as arguments (or builds one per complex of the
# equivalence) and two suspensions of one complex are two objects; (4) the suspended morphisms are `:generator` and memoised; they are linear, so
# the maps are the same as applied to combinations; (5) complexes with generators below degree 0 (bicones) are refused.

"The generator `s` of degree 0 of a suspension."
struct SBase end
const S_BASE_GENERATOR = SBase()
Base.isless(::SBase, ::SBase) = false

"""
    suspension_graded_module(M) -> GradedModule

The graded module of the suspension: `s` in degree 0, nothing in degree 1, the generators of `M` of degree `n - 1` in degree ``n \\ge 2``
(ordered as in `M`; `s` is the only generator of its degree). Effective iff `M` is. Maximum degree `M.maxdeg + 1`.
"""
function suspension_graded_module(M::GradedModule{G}; name::AbstractString = "") where {G}
    M.mindeg == 0 || throw(ArgumentError("suspension: $(M.name) has generators below degree 0"))
    SG = Union{SBase,G}
    basis = is_effective(M) ? (n -> n == 0 ? SG[S_BASE_GENERATOR] : n == 1 ? SG[] : SG[g for g in Teocalli.basis(M, n - 1)]) : nothing
    lt = (a, b) -> (a isa SBase || b isa SBase) ? false : M.lt(a, b)
    return graded_module(SG; basis = basis, lt = lt, base_generator = S_BASE_GENERATOR, maxdeg = M.maxdeg >= NO_MAXDEG ? NO_MAXDEG : M.maxdeg + 1,
                         name = isempty(name) ? "S($(M.name))" : String(name))
end

"""
    suspension_complex(C) -> ChainComplex

The reduced suspension of `C` (see the header). `C` must have one generator in degree 0 and a zero differential on degree 1 (the second is
checked on the generators of degree 2 of the suspension, when their boundary is asked for).
"""
function suspension_complex(C::ChainComplex{G}; name::AbstractString = "S($(C.name))") where {G}
    SG = Union{SBase,G}
    M = suspension_graded_module(C.graded_module; name = name)
    dfn = function (n, g)
        g isa SBase && return Tuple{SG,Int}[]
        id = intern!(interner(C, n - 1), g)
        c = differential_of_generator(C, n - 1, id)
        if n == 2
            iszero(c) || throw(ArgumentError("suspension: the differential of $(C.name) is not zero on the generator $g of degree 1 (the suspension is the reduced one: C_0 is one generator and d_1 = 0)"))
            return Tuple{SG,Int}[]
        end
        return Tuple{SG,Int}[(h, k) for (h, k) in generator_terms(C, c)]
    end
    mx = C.maxdeg >= NO_MAXDEG ? NO_MAXDEG : C.maxdeg + 1
    return chain_complex(M, dfn; maxdeg = min(mx, M.maxdeg), name = name)
end

"""
    suspension_morphism(m, S, T) -> Morphism

`Sigma m: S -> T`, where `S = suspension_complex(m.source)` and `T = suspension_complex(m.target)` are given (they have to be the very complexes
the suspension of a reduction or an equivalence is built on). The zero morphism gives the zero morphism, the identity the identity.
"""
function suspension_morphism(m::Morphism, S::ChainComplex, T::ChainComplex)
    is_zero_morphism(m) && return zero_morphism(S, T; degree = m.degree)
    (is_identity_morphism(m) && S.graded_module === T.graded_module) && return identity_morphism(S)
    d = m.degree
    rule = function (n, id)
        g = generator(interner(S.graded_module, n), id)
        if g isa SBase
            return d == 0 ? make_combination(T, 0, Tuple{SBase,Int}[(S_BASE_GENERATOR, 1)]) : zero_combination(n + d)
        end
        c = apply_to_generator(m, n - 1, intern!(interner(m.source, n - 1), g))
        iszero(c) && return zero_combination(n + d)
        n + d >= 2 || throw(ArgumentError("suspension_morphism: $(m.name) sends a generator of degree $(n - 1) to degree $(n - 1 + d), which the suspension does not have"))
        return make_combination(T, n + d, generator_terms(m.target, c))
    end
    return build_morphism(S, T, d, rule; strategy = :generator, name = "S($(m.name))", origin = (:suspension_morphism, m))
end

"""
    suspension_reduction(ρ; top_complex = suspension_complex(ρ.top_complex), bottom_complex = suspension_complex(ρ.bottom_complex)) -> Reduction

`f`, `g`, `h` suspended; a trivial reduction gives the trivial reduction of the suspension.
"""
function suspension_reduction(ρ::Reduction; top_complex::Union{Nothing,ChainComplex} = nothing, bottom_complex::Union{Nothing,ChainComplex} = nothing)
    St = top_complex === nothing ? suspension_complex(ρ.top_complex) : top_complex
    is_trivial_reduction(ρ) && return trivial_reduction(St)
    Sb = bottom_complex === nothing ? suspension_complex(ρ.bottom_complex) : bottom_complex
    return build_reduction(St, Sb, suspension_morphism(ρ.f, St, Sb), suspension_morphism(ρ.g, Sb, St), suspension_morphism(ρ.h, St, St);
                      name = "S($(ρ.name))", origin = (:suspension_reduction, ρ))
end

"""
    suspension_equivalence(E; left_complex, top_complex, right_complex) -> Equivalence

`Sigma left_complex <= Sigma top_complex => Sigma right_complex`, each complex suspended once (pass `left_complex` to use an existing suspension, for instance the chain
complex of the suspended simplicial set). The equivalence of a suspension is the suspension of the equivalence of the space.
"""
function suspension_equivalence(E::Equivalence; left_complex::Union{Nothing,ChainComplex} = nothing, top_complex::Union{Nothing,ChainComplex} = nothing,
                                right_complex::Union{Nothing,ChainComplex} = nothing)
    St = top_complex === nothing ? suspension_complex(E.top_complex) : top_complex
    Sl = left_complex === nothing ? (E.left_complex === E.top_complex ? St : suspension_complex(E.left_complex)) : left_complex
    Sr = right_complex === nothing ? (E.right_complex === E.top_complex ? St : suspension_complex(E.right_complex)) : right_complex
    return build_equivalence(suspension_reduction(E.left_reduction; top_complex = St, bottom_complex = Sl), suspension_reduction(E.right_reduction; top_complex = St, bottom_complex = Sr);
                      name = "S($(E.name))", origin = (:suspension_equivalence, E))
end

"""
    suspension_coalgebra(co) -> Coalgebra

The suspension of a coalgebra: the complex ``\\Sigma C`` with the coproduct `s -> s (x) s` and `g -> s (x) g + g (x) s` for the generators of
degree >= 2 (the suspension has no cup products).
"""
function suspension_coalgebra(co::Coalgebra; name::AbstractString = "S($(co.name))")
    SC = suspension_complex(co.C; name = name)
    T = tensor_product(SC, SC)
    s = intern!(interner(SC, 0), S_BASE_GENERATOR)
    rule = function (n, id)
        n == 0 && return tensor_combination(T, 0, [(0, s, s, 1)])
        return tensor_combination(T, n, [(0, s, id, 1), (n, id, s, 1)])
    end
    return coalgebra(SC, rule; strategy = :generator, name = name, tensor = T)
end
