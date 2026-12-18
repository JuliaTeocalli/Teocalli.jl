# SPDX-License-Identifier: GPL-3.0-or-later
# Elementary operations on morphisms and chain complexes: the unit complex, zero and identity morphisms, negation, scalar
# multiples, composition, sum and difference. A result has strategy :generator only if its operands do; a zero or identity operand
# short-cuts (recognised by the head of `origin`); sums and differences with an identity operand are :combination; composition, sum and
# difference require the graded modules to be the same object (`===`).

"""
    z_chain_complex() -> ChainComplex

The unit complex: one generator `:z_generator` in degree 0, zero differential. Each call makes a new graded module; pass one value
around when morphisms into it are to be composed (there is no registry of complexes).
"""
function z_chain_complex()
    M = graded_module(Symbol; basis = n -> n == 0 ? [:z_generator] : Symbol[], name = "Z")
    return chain_complex(M, (n, g) -> Tuple{Symbol,Int}[]; name = "Z")
end

is_zero_morphism(m::Morphism) = m.origin[1] === :zero_morphism
is_identity_morphism(m::Morphism) = m.origin[1] === :identity_morphism

"""
    zero_morphism(source, target = source; degree = 0) -> Morphism

The zero morphism of degree `degree` from `source` to `target`.
"""
zero_morphism(source, target = source; degree::Integer = 0) =
    build_morphism(source, target, degree, c -> zero_combination(c.degree + degree); strategy = :combination, name = "0", origin = (:zero_morphism, Int(degree)))

"""
    identity_morphism(C) -> Morphism

The identity of `C`.
"""
identity_morphism(C) = build_morphism(C, C, 0, identity; strategy = :combination, name = "id", origin = (:identity_morphism,))

"""
    negate(m) -> Morphism

The morphism `-m`.
"""
function negate(m::Morphism)
    is_zero_morphism(m) && return m
    return build_morphism(m.source, m.target, m.degree, c -> negate_combination(apply(m, c)); strategy = :combination, name = "-$(m.name)", origin = (:negate, m))
end

"""
    n_morphism(n, m) -> Morphism

The scalar multiple `n * m`.
"""
function n_morphism(n::Integer, m::Morphism)
    iszero(n) && return zero_morphism(m.source, m.target; degree = m.degree)
    n == 1 && return m
    return build_morphism(m.source, m.target, m.degree, c -> n_combination(n, apply(m, c)); strategy = :combination, name = "$n*$(m.name)", origin = (:n_morphism, Int(n), m))
end

function result_strategy(m1::Morphism, m2::Morphism, strategy)
    strategy === nothing || return strategy
    return (m1.strategy === :generator && m2.strategy === :generator) ? :generator : :combination
end

"""
    compose(m1, m2; strategy = nothing) -> Morphism

The composite `m1 ∘ m2`: source `m2.source`, target `m1.target`, degree `m1.degree + m2.degree`. Throws `ArgumentError` unless
`m2.target.graded_module === m1.source.graded_module`. A zero operand gives a zero morphism, an identity operand returns the other one. Complexes stand
for their differentials.
"""
function compose(m1::Morphism, m2::Morphism; strategy = nothing)
    m2.target.graded_module === m1.source.graded_module || throw(ArgumentError("cmps: target of the right factor and source of the left factor are different graded modules"))
    degree = m1.degree + m2.degree
    (is_zero_morphism(m1) || is_zero_morphism(m2)) && return zero_morphism(m2.source, m1.target; degree)
    is_identity_morphism(m1) && return m2
    is_identity_morphism(m2) && return m1
    s = result_strategy(m1, m2, strategy)
    rule = s === :generator ? ((n, id) -> apply(m1, apply_to_generator(m2, n, id))) : (c -> apply(m1, apply(m2, c)))
    return build_morphism(m2.source, m1.target, degree, rule; strategy = s, name = "$(m1.name)∘$(m2.name)", origin = (:compose, m1, m2, s))
end
compose(C::ChainComplex, m::Morphism; kw...) = compose(differential(C), m; kw...)
compose(m::Morphism, C::ChainComplex; kw...) = compose(m, differential(C); kw...)
compose(C1::ChainComplex, C2::ChainComplex; kw...) = compose(differential(C1), differential(C2); kw...)

function check_same_shape(what::AbstractString, m1::Morphism, m2::Morphism)
    (m1.source.graded_module === m2.source.graded_module && m1.target.graded_module === m2.target.graded_module) || throw(ArgumentError("$what: different graded modules"))
    m1.degree == m2.degree || throw(ArgumentError("$what: degrees $(m1.degree) and $(m2.degree) differ"))
    return nothing
end

function sum_strategy(m1::Morphism, m2::Morphism, strategy)
    (is_identity_morphism(m1) || is_identity_morphism(m2)) && return :combination
    return result_strategy(m1, m2, strategy)
end

"""
    morphism_add(m1, m2; strategy = nothing) -> Morphism

The sum `m1 + m2` of two morphisms of the same degree between the same graded modules.
"""
function morphism_add(m1::Morphism, m2::Morphism; strategy = nothing)
    check_same_shape("morphism_add", m1, m2)
    is_zero_morphism(m1) && return m2
    is_zero_morphism(m2) && return m1
    s = sum_strategy(m1, m2, strategy)
    rule = s === :generator ? ((n, id) -> add_combinations(apply_to_generator(m1, n, id), apply_to_generator(m2, n, id))) : (c -> add_combinations(apply(m1, c), apply(m2, c)))
    return build_morphism(m1.source, m1.target, m1.degree, rule; strategy = s, name = "$(m1.name)+$(m2.name)", origin = (:morphism_add, m1, m2, s))
end

"""
    morphism_subtract(m1, m2; strategy = nothing) -> Morphism

The difference `m1 - m2` of two morphisms of the same degree between the same graded modules.
"""
function morphism_subtract(m1::Morphism, m2::Morphism; strategy = nothing)
    check_same_shape("morphism_subtract", m1, m2)
    is_zero_morphism(m2) && return m1
    is_zero_morphism(m1) && return negate(m2)
    s = sum_strategy(m1, m2, strategy)
    rule = s === :generator ? ((n, id) -> subtract_combinations(apply_to_generator(m1, n, id), apply_to_generator(m2, n, id))) : (c -> subtract_combinations(apply(m1, c), apply(m2, c)))
    return build_morphism(m1.source, m1.target, m1.degree, rule; strategy = s, name = "$(m1.name)-$(m2.name)", origin = (:morphism_subtract, m1, m2, s))
end

"""
    change_source_target(m, source, target; degree = m.degree) -> Morphism

The same rule `rule` and strategy with another source and target (on the same graded modules for the ids to mean the same
generators). It has a fresh memo.
"""
change_source_target(m::Morphism, source, target; degree::Integer = m.degree) =
    build_morphism(source, target, degree, m.rule; strategy = m.strategy, name = m.name, origin = (:change_source_target, m, source.name, target.name))
