# SPDX-License-Identifier: GPL-3.0-or-later
# Tensor products of chain complexes, morphisms, reductions and equivalences.
#
# Conventions: a generator of degree n is a pair of generators (a, b) of degrees p and n - p, ordered by (p, a, b)
# lexicographically (a and b in the order of their own complexes); the basis lists p = 0..n, `a` outer, `b` inner;
#     d(a (x) b) = da (x) b + (-1)^|a| a (x) db;
#     (f (x) g)(a (x) b) = (-1)^(|g| |a|) f a (x) g b          (the sign applies iff g has odd degree and |a| is odd);
#     tensor of reductions: f = f1 (x) f2, g = g1 (x) g2, h = h1 (x) (g2 f2) + 1 (x) h2;
#     tensor of equivalences: the tensors of the left reductions and of the right ones.
# Both trivial reductions give the trivial reduction of the tensor product of the bottoms.
#
# Further conventions: a generator is `TensorGenerator(p, id1, id2)` with the ids of the component generators in their own graded modules;
# the maximum degree is the smaller of the two, since the generators of degree n involve both complexes up to degree n; the complexes
# may have `mindeg` -1 (a bicone) or 0, and the tensor product has the generators of all pairs, `mindeg` the sum of the two (so that `h`
# of a tensor of reductions of such tops is right on the degree -1 generators too); there is no registry of tensor products, so the
# source and target of tensored morphisms are passed explicitly (`source`, `target`) whenever they must be the very graded modules of
# other tensor products (as inside the reductions and equivalences); the morphism of a tensor product is `:generator` and memoised,
# the sign is applied to a fresh combination, coefficients are checked.

"A generator `a (x) b` of a tensor product: the degree `p` of `a`, and the ids of `a` and `b` in their own complexes."
struct TensorGenerator
    p::Int32
    g1::Int32
    g2::Int32
end
tensor_product_lt(a::TensorGenerator, b::TensorGenerator) = (a.p, a.g1, a.g2) < (b.p, b.g1, b.g2)

"""
    tensor_graded_module(C1, C2; name = "") -> GradedModule

The graded module of the tensor product: `(C1 (x) C2)_n = sum_{p=0..n} C1_p (x) C2_{n-p}`. Effective iff both are. `base_generator` is the tensor
of the base generators when both have one.
"""
function tensor_graded_module(C1::ChainComplex, C2::ChainComplex; name::AbstractString = "")
    M1, M2 = C1.graded_module, C2.graded_module
    (M1.mindeg <= 0 && M2.mindeg <= 0) || throw(ArgumentError("tensor_product: both complexes need mindeg <= 0"))
    m1, m2 = M1.mindeg, M2.mindeg
    basis = if is_effective(M1) && is_effective(M2)
        n -> n < m1 + m2 ? TensorGenerator[] :
             TensorGenerator[TensorGenerator(p, i, j) for p in m1:n - m2 for i in 1:generator_count(M1, p) for j in 1:generator_count(M2, n - p)]
    else
        nothing
    end
    base_generator = nothing
    if M1.base_generator !== nothing && M2.base_generator !== nothing
        base_generator = TensorGenerator(0, intern!(interner(M1, 0), M1.base_generator), intern!(interner(M2, 0), M2.base_generator))
    end
    nm = isempty(name) ? "$(C1.name)(x)$(C2.name)" : String(name)
    return graded_module(TensorGenerator; basis = basis, lt = tensor_product_lt, base_generator = base_generator, maxdeg = min(C1.maxdeg + m2, C2.maxdeg + m1), mindeg = m1 + m2, name = nm)
end

"""
    tensor_product(C1, C2) -> ChainComplex

The tensor product of two chain complexes, with the differential of the header. Pass `M` (the graded module of another tensor product of the
same graded modules) to share ids with it.
"""
function tensor_product(C1::ChainComplex, C2::ChainComplex; M::GradedModule = tensor_graded_module(C1, C2))
    dfn = function (n, t)
        p = Int(t.p); q = n - p
        ts = Tuple{TensorGenerator,Int}[]
        if p > C1.graded_module.mindeg
            for (j, k) in terms(differential_of_generator(C1, p, t.g1))
                push!(ts, (TensorGenerator(p - 1, j, t.g2), k))
            end
        end
        if q > C2.graded_module.mindeg
            odd = isodd(p)
            for (j, k) in terms(differential_of_generator(C2, q, t.g2))
                push!(ts, (TensorGenerator(p, t.g1, j), odd ? checked_neg(k) : k))
            end
        end
        return ts
    end
    return chain_complex(M, dfn; maxdeg = M.maxdeg, name = M.name)
end

check_tensor(what::AbstractString, C::ChainComplex) = C.graded_module isa GradedModule{TensorGenerator} || throw(ArgumentError("$what: $(C.name) is not a tensor product"))

"""
    tensor_product(f, g; source = tensor_product(f.source, g.source), target = tensor_product(f.target, g.target)) -> Morphism

The tensor product of two morphisms, of degree `f.degree + g.degree`: `(f (x) g)(a (x) b) = (-1)^(|g| |a|) f a (x) g b`. Two identities
give the identity (when `source` and `target` share their graded module), and a zero operand a zero morphism. `source` and `target` must
be tensor products of the sources and of the targets, and are to be passed when the result is combined with other morphisms.
"""
function tensor_product(f::Morphism, g::Morphism; source = nothing, target = nothing)
    S = source === nothing ? tensor_product(f.source, g.source) : source
    T = target === nothing ? tensor_product(f.target, g.target) : target
    check_tensor("tensor_product of morphisms", S); check_tensor("tensor_product of morphisms", T)
    degree = f.degree + g.degree
    (is_identity_morphism(f) && is_identity_morphism(g) && S.graded_module === T.graded_module) && return identity_morphism(S)
    (is_zero_morphism(f) || is_zero_morphism(g)) && return zero_morphism(S, T; degree)
    oddg = isodd(g.degree)
    rule = function (n, id)
        t = generator(interner(S.graded_module, n), id)
        p = Int(t.p); q = n - p
        fa = apply_to_generator(f, p, t.g1)
        gb = apply_to_generator(g, q, t.g2)
        (iszero(fa) || iszero(gb)) && return zero_combination(n + degree)
        sgn = (oddg && isodd(p)) ? -1 : 1
        I = interner(T.graded_module, n + degree)
        ids = Int32[]; coefficients = Int[]
        pairs = 0
        for (i, a) in terms(fa), (j, b) in terms(gb)
            # the product of two long combinations is one evaluation that can allocate tens of GiB between two other check points
            (pairs += 1) & 4095 == 0 && check_budget("a tensor product of two combinations")
            push!(ids, intern!(I, TensorGenerator(fa.degree, i, j)))
            push!(coefficients, checked_mul(checked_mul(a, b), sgn))
        end
        return combination_from_terms(n + degree, ids, coefficients)
    end
    return build_morphism(S, T, degree, rule; strategy = :generator, name = "$(f.name)(x)$(g.name)", origin = (:tensor_product, f, g))
end

"""
    tensor_product(ρ1, ρ2; top_complex = tensor_product(ρ1.top_complex, ρ2.top_complex), bottom_complex = tensor_product(ρ1.bottom_complex, ρ2.bottom_complex)) -> Reduction

The tensor product of two reductions: `f = f1 (x) f2`, `g = g1 (x) g2`, `h = h1 (x) (g2 f2) + 1 (x) h2`. Two trivial reductions give
the trivial reduction of the tensor product. Pass `top_complex` (and `bottom_complex`) to share the graded modules with another tensor product.
"""
function tensor_product(ρ1::Reduction, ρ2::Reduction; top_complex = nothing, bottom_complex = nothing)
    T = top_complex === nothing ? tensor_product(ρ1.top_complex, ρ2.top_complex) : top_complex
    if is_trivial_reduction(ρ1) && is_trivial_reduction(ρ2)
        return trivial_reduction(T)
    end
    B = bottom_complex === nothing ? tensor_product(ρ1.bottom_complex, ρ2.bottom_complex) : bottom_complex
    f = tensor_product(ρ1.f, ρ2.f; source = T, target = B)
    g = tensor_product(ρ1.g, ρ2.g; source = B, target = T)
    h = morphism_add(tensor_product(ρ1.h, compose(ρ2.g, ρ2.f); source = T, target = T),
                 tensor_product(identity_morphism(ρ1.top_complex), ρ2.h; source = T, target = T))
    return build_reduction(T, B, f, g, h; name = "$(ρ1.name)(x)$(ρ2.name)", origin = (:tensor_product, ρ1, ρ2))
end

"""
    tensor_product(E1, E2; left_complex = nothing) -> Equivalence

The tensor product of two homotopy equivalences: both reductions tensored over the common top `E1.top_complex (x) E2.top_complex`. Pass `left_complex`, a
tensor product of the left bottoms, to make it the left bottom of the result (and the top, when both left reductions are trivial).
"""
function tensor_product(E1::Equivalence, E2::Equivalence; left_complex = nothing)
    trivial_left = is_trivial_reduction(E1.left_reduction) && is_trivial_reduction(E2.left_reduction)
    T = (trivial_left && left_complex !== nothing) ? left_complex : tensor_product(E1.top_complex, E2.top_complex)
    return build_equivalence(tensor_product(E1.left_reduction, E2.left_reduction; top_complex = T, bottom_complex = left_complex), tensor_product(E1.right_reduction, E2.right_reduction; top_complex = T);
                      name = "$(E1.name)(x)$(E2.name)", origin = (:tensor_product, E1, E2))
end
