# SPDX-License-Identifier: GPL-3.0-or-later
# Direct sums of chain complexes, morphisms and equivalences.
#
# (C1 + C2)_n = C1_n + C2_n, the generators of C1 first; the differential and the morphisms act componentwise. The base generator is that of C1.
# A generator is `DirectSumGenerator(tag, id)` with the id of the component generator in its own complex; the morphisms are `:generator`
# and memoised; the equivalence of a direct sum takes the equivalences of the summands as arguments.

"A generator of a direct sum: `tag` 0 (from C1) or 1 (from C2), and the id of the generator in its complex."
struct DirectSumGenerator
    tag::Int8
    id::Int32
end
dsum_lt(a::DirectSumGenerator, b::DirectSumGenerator) = (a.tag, a.id) < (b.tag, b.id)

"""
    direct_sum_graded_module(C1, C2) -> GradedModule

The graded module `C1_n + C2_n`, the generators of `C1` first. Effective iff both complexes are.
"""
function direct_sum_graded_module(C1::ChainComplex, C2::ChainComplex; name::AbstractString = "")
    basis = if is_effective(C1) && is_effective(C2)
        n -> vcat(DirectSumGenerator[DirectSumGenerator(Int8(0), Int32(i)) for i in 1:generator_count(C1, n)], DirectSumGenerator[DirectSumGenerator(Int8(1), Int32(j)) for j in 1:generator_count(C2, n)])
    else
        nothing
    end
    base_generator = C1.graded_module.base_generator === nothing ? nothing : DirectSumGenerator(Int8(0), intern!(interner(C1, 0), C1.graded_module.base_generator))
    return graded_module(DirectSumGenerator; basis = basis, lt = dsum_lt, base_generator = base_generator, maxdeg = min(C1.maxdeg, C2.maxdeg), mindeg = min(C1.graded_module.mindeg, C2.graded_module.mindeg),
                         name = isempty(name) ? "$(C1.name)+$(C2.name)" : String(name))
end

dsum_terms(tag::Integer, c::Combination) = Tuple{DirectSumGenerator,Int}[(DirectSumGenerator(Int8(tag), Int32(i)), k) for (i, k) in terms(c)]

"""
    direct_sum(C1, C2; M) -> ChainComplex

The direct sum of `C1` and `C2` with the componentwise differential.
"""
function direct_sum(C1::ChainComplex, C2::ChainComplex; M::GradedModule{DirectSumGenerator} = direct_sum_graded_module(C1, C2))
    dfn = (n, g) -> g.tag == 0 ? dsum_terms(0, differential_of_generator(C1, n, g.id)) : dsum_terms(1, differential_of_generator(C2, n, g.id))
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = M.name)
end

function check_dsum(what::AbstractString, C::ChainComplex)
    C.graded_module isa GradedModule{DirectSumGenerator} || throw(ArgumentError("$what: $(C.name) is not a direct sum"))
    return nothing
end

"""
    direct_sum_morphism(source, target, m1, m2) -> Morphism

`m1 + m2` between direct sums (the two morphisms have the same degree).
"""
function direct_sum_morphism(source::ChainComplex, target::ChainComplex, m1::Morphism, m2::Morphism)
    check_dsum("direct_sum_morphism", source); check_dsum("direct_sum_morphism", target)
    m1.degree == m2.degree || throw(ArgumentError("direct_sum_morphism: non-coherent degrees $(m1.degree), $(m2.degree)"))
    d = m1.degree
    rule = function (n, id)
        g = generator(interner(source.graded_module, n), id)
        c = g.tag == 0 ? apply_to_generator(m1, n, g.id) : apply_to_generator(m2, n, g.id)
        return make_combination(target, n + d, dsum_terms(g.tag, c))
    end
    return build_morphism(source, target, d, rule; strategy = :generator, name = "($(m1.name))+($(m2.name))", origin = (:direct_sum_morphism, m1, m2))
end

"""
    direct_sum_equivalence(E1, E2) -> Equivalence

The equivalence `left_complex1 + left_complex2 <= top_complex1 + top_complex2 => right_complex1 + right_complex2` with the componentwise maps (each direct sum built once).
"""
function direct_sum_equivalence(E1::Equivalence, E2::Equivalence)
    L = direct_sum(E1.left_complex, E2.left_complex); T = direct_sum(E1.top_complex, E2.top_complex); R = direct_sum(E1.right_complex, E2.right_complex)
    left_reduction = build_reduction(T, L, direct_sum_morphism(T, L, E1.left_reduction.f, E2.left_reduction.f), direct_sum_morphism(L, T, E1.left_reduction.g, E2.left_reduction.g), direct_sum_morphism(T, T, E1.left_reduction.h, E2.left_reduction.h);
                       name = "dsum.l", origin = (:direct_sum_equivalence, :left_reduction))
    right_reduction = build_reduction(T, R, direct_sum_morphism(T, R, E1.right_reduction.f, E2.right_reduction.f), direct_sum_morphism(R, T, E1.right_reduction.g, E2.right_reduction.g), direct_sum_morphism(T, T, E1.right_reduction.h, E2.right_reduction.h);
                       name = "dsum.r", origin = (:direct_sum_equivalence, :right_reduction))
    return build_equivalence(left_reduction, right_reduction; name = "dsum($(E1.name),$(E2.name))", origin = (:direct_sum_equivalence, E1, E2))
end
