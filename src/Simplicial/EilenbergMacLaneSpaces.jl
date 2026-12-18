# SPDX-License-Identifier: GPL-3.0-or-later
# Eilenberg-MacLane spaces of degree 1: K(Z, 1) (the bar construction of Z) with its effective homology (a reduction to the
# circle), K(Z/2, 1) = RP^infinity (on `real_projective_bar_model`), K(Z/m, 1) (the nerve of the cyclic group), and the `EMSpace`
# record that carries a simplicial group together with its chain complex and its effective homology.
#
# A generator of K(Z, 1) is the bar (k_1, ..., k_n) of nonzero integers (a `Vector{Int}`), n its dimension; d_0 drops k_1, d_n drops k_n, d_i
# replaces k_i, k_{i+1} by their sum (a zero sum gives the degenerate simplex s_{i-1} of the rest); the product is the sum of bars
# position by position and the inverse the negative. The order of generators is the lexicographic order of the bars. Bit j - 1 of a degeneracy is
# set where the bar has a 0 at position j.
#
# Implementation: an `EMSpace` bundles the group, its chain complex and its effective homology; coefficients and bar entries are
# checked integers; `em_z1_reduction`'s f and g add up the coefficients of all terms (in the degrees where they are applied the
# combinations have one generator); `k_z2_1`'s group is built on a fresh RP^infinity (no shared object is mutated).

"""
    EMSpace{G}

A simplicial group `group` (an Eilenberg-MacLane space as a simplicial abelian group), its normalized chain complex `chains` (on the graded
module of the group's set) and an effective homology `effective_equivalence: C(K) <= T => R` whose left bottom is `chains`. ``\\pi`` and `n` say which space
it is (``\\pi`` is `0` for Z, `m` for ``\\mathbb{Z}/m``). `cache` memoises objects that must be shared.
"""
struct EMSpace{G}
    name::String
    pi::Int
    n::Int
    group::SimplicialGroup{G}
    chains::ChainComplex{G}
    effective_equivalence::Equivalence
    cache::Dict{Symbol,Any}      # memo of derived objects (the bar data of `bar_data`)
end
EMSpace{G}(name, pi, n, group, chains, effective_equivalence) where {G} = EMSpace{G}(String(name), Int(pi), Int(n), group, chains, effective_equivalence, Dict{Symbol,Any}())

# ---- the bars of K(Z, 1) -----------------------------------------------------------------------------------------------------------

const EMZ1Generator = Vector{Int}

"""
    z_bar_abstract_simplex(bar) -> AbstractSimplex{EMZ1Generator}

The abstract simplex with the integer list `bar` (zeros allowed): a 0 at position `j` is the degeneracy bit `j - 1`.
"""
function z_bar_abstract_simplex(bar::AbstractVector{<:Integer})
    degeneracy = 0; out = Int[]
    for (j, k) in enumerate(bar)
        k == 0 ? (degeneracy |= 1 << (j - 1)) : push!(out, Int(k))
    end
    return AbstractSimplex{EMZ1Generator}(degeneracy, out)
end

"""
    z_abstract_simplex_bar(a) -> Vector{Int}

The full integer list of the abstract simplex `a` (zeros where it is degenerate).
"""
function z_abstract_simplex_bar(a::AbstractSimplex)
    out = Int[]; degeneracy = a.degeneracy; p = 1
    while degeneracy != 0 || p <= length(a.geometric_simplex)
        if isodd(degeneracy)
            push!(out, 0)
        else
            push!(out, a.geometric_simplex[p]); p += 1
        end
        degeneracy >>= 1
    end
    return out
end

"""
    kz1_face(i, m, bar) -> AbstractSimplex

``d_{i}`` of the generator `bar` of dimension `m`.
"""
function kz1_face(i::Integer, m::Integer, bar::EMZ1Generator)
    i == 0 && return AbstractSimplex{EMZ1Generator}(0, bar[2:end])
    i == m && return AbstractSimplex{EMZ1Generator}(0, bar[1:end - 1])
    s = Base.checked_add(bar[i], bar[i + 1])
    s == 0 && return AbstractSimplex{EMZ1Generator}(1 << (i - 1), vcat(bar[1:i - 1], bar[i + 2:end]))
    return AbstractSimplex{EMZ1Generator}(0, vcat(bar[1:i - 1], [s], bar[i + 2:end]))
end

"""
    em_z1_group_multiplication(m, c) -> AbstractSimplex

The product of the two components of the nondegenerate simplex `c` of dimension `m` of `K(Z,1) x K(Z,1)`.
"""
function em_z1_group_multiplication(m::Integer, c::ProductSimplex{EMZ1Generator,EMZ1Generator})
    p1 = 1; p2 = 1; degeneracy = 0; out = Int[]
    for idx in 1:m
        b1 = (c.degeneracy1 >> (idx - 1)) & 1; b2 = (c.degeneracy2 >> (idx - 1)) & 1
        item = if b1 == 0 && b2 == 0
            s = Base.checked_add(c.g1[p1], c.g2[p2]); p1 += 1; p2 += 1; s
        elseif b1 == 0
            p1 += 1; c.g1[p1 - 1]
        elseif b2 == 0
            p2 += 1; c.g2[p2 - 1]
        else
            0
        end
        item == 0 ? (degeneracy |= 1 << (idx - 1)) : push!(out, item)
    end
    return AbstractSimplex{EMZ1Generator}(degeneracy, out)
end

"""
    kz1_grin(m, bar) -> AbstractSimplex

The inverse of the generator `bar`: all entries negated.
"""
kz1_grin(m::Integer, bar::EMZ1Generator) = AbstractSimplex{EMZ1Generator}(0, Int[Base.checked_neg(k) for k in bar])

"""
    k_z_1() -> EMSpace

The simplicial group K(Z, 1) (locally effective) with the effective homology of `em_z1_effective_homology`.
"""
function k_z_1()
    set = simplicial_set(EMZ1Generator; face = kz1_face, basis = nothing, lt = isless, base_point = Int[], name = "K(Z,1)")
    grp = simplicial_group(set, em_z1_group_multiplication; grin = kz1_grin, name = "K(Z,1)")
    C = simplicial_set_chain_complex(set)
    return EMSpace{EMZ1Generator}("K(Z,1)", 0, 1, grp, C, em_z1_effective_homology(C))
end

# ---- the circle and the reduction C(K(Z, 1)) => C(S^1) -------------------------------------------------------------------------------

"""
    circle() -> ChainComplex{Symbol}

The chain complex with the generators `*` (degree 0) and `s1` (degree 1) and zero differential.
"""
function circle()
    M = graded_module(Symbol; basis = n -> n == 0 ? [:*] : n == 1 ? [:s1] : Symbol[], lt = (a, b) -> false, base_generator = :*, name = "circle")
    return chain_complex(M, (n, g) -> Tuple{Symbol,Int}[]; name = "circle")
end

"""
    em_z1_reduction(C, S) -> Reduction

The reduction ``C(K(\\mathbb{Z}, 1)) \\Rightarrow S`` of the chain complex `C` of ``K(\\mathbb{Z}, 1)`` onto the circle `S` (see `circle`).

- `f` sends the bar `(k)` to ``k \\cdot s_1`` and the point to `*`.
- `g` sends ``s_1`` to the bar `(1)`.
- `h` sends `(k, tail)` to ``-\\sum_{i=1}^{k-1} (1, i, tail)`` for ``k > 0``, and to ``+\\sum_{i=k}^{-1} (1, i, tail)`` for ``k < 0``. It sends the point to 0.
"""
function em_z1_reduction(C::ChainComplex, S::ChainComplex)
    IS0 = interner(S.graded_module, 0); IS1 = interner(S.graded_module, 1)
    id0 = intern!(IS0, :*); id1 = intern!(IS1, :s1)
    fintr = function (c::Combination)
        if c.degree == 0
            return iszero(c) ? zero_combination(0) : term_combination(0, id0, sum(c.coefficients))
        elseif c.degree == 1
            I = interner(C.graded_module, 1)
            r = 0
            for (id, k) in terms(c)
                r = Base.checked_add(r, Base.checked_mul(k, generator(I, id)[1]))
            end
            return r == 0 ? zero_combination(1) : term_combination(1, id1, r)
        end
        return zero_combination(c.degree)
    end
    gintr = function (c::Combination)
        iszero(c) && return zero_combination(c.degree)
        c.degree in (0, 1) || throw(ArgumentError("kz1 g: degree $(c.degree)"))
        return term_combination(c.degree, intern!(interner(C.graded_module, c.degree), c.degree == 0 ? Int[] : [1]), sum(c.coefficients))
    end
    hintr = function (n, id)
        n == 0 && return zero_combination(1)
        bar = generator(interner(C.graded_module, n), id)
        k1 = bar[1]; tail = bar[2:end]
        I = interner(C.graded_module, n + 1)
        if k1 > 0
            ids = Int32[intern!(I, vcat([1, i], tail)) for i in 1:k1 - 1]
            return combination_from_terms(n + 1, ids, fill(-1, length(ids)))
        else
            ids = Int32[intern!(I, vcat([1, i], tail)) for i in k1:-1]
            return combination_from_terms(n + 1, ids, fill(1, length(ids)))
        end
    end
    f = build_morphism(C, S, 0, fintr; strategy = :combination, name = "em_z1_reduction_f")
    g = build_morphism(S, C, 0, gintr; strategy = :combination, name = "em_z1_reduction_g")
    h = build_morphism(C, C, 1, hintr; strategy = :generator, name = "em_z1_reduction_h")
    return build_reduction(C, S, f, g, h; name = "em_z1_reduction", origin = (:em_z1_reduction,))
end

"""
    em_z1_effective_homology(C) -> Equivalence

`C(K(Z,1)) <= C(K(Z,1)) => circle`: the trivial left reduction and `em_z1_reduction`.
"""
em_z1_effective_homology(C::ChainComplex) = build_equivalence(trivial_reduction(C), em_z1_reduction(C, circle()); name = "em_z1_effective_homology", origin = (:em_z1_effective_homology,))

# ---- K(Z/2, 1) = RP^infinity ---------------------------------------------------------------------------------------------------------

"""
    em_z2_1_group_multiplication(m, c) -> AbstractSimplex

The product in ``\\mathbb{RP}^{\\infty}``: the bar addition mod 2: the result is degenerate at the bits where the two degeneracy operators agree (the
nondegenerate positions of the two factors are complementary), and nondegenerate of dimension `m - count_ones(degeneracy)` there.
"""
function em_z2_1_group_multiplication(m::Integer, c::ProductSimplex{Int,Int})
    degeneracy = mask(m) - xor(c.degeneracy1, c.degeneracy2)
    return AbstractSimplex{Int}(degeneracy, Int(m) - count_ones(degeneracy))
end

"""
    k_z2_1() -> EMSpace

The simplicial group ``K(\\mathbb{Z}/2, 1)`` on `real_projective_bar_model()`, with the identity as inverse. Its basis is effective, so its effective homology is
the trivial equivalence.
"""
function k_z2_1()
    set = real_projective_bar_model()
    grp = simplicial_group(set, em_z2_1_group_multiplication; grin = (m, g) -> AbstractSimplex{Int}(0, g), name = "K(Z/2,1)")
    C = simplicial_set_chain_complex(set)
    return EMSpace{Int}("K(Z/2,1)", 2, 1, grp, C, trivial_equivalence(C))
end

"""
    z2_bar_abstract_simplex(bar) -> AbstractSimplex{Int}
    z2_abstract_simplex_bar(a) -> Vector{Int}

Between the 0/1 lists and the abstract simplices of ``\\mathbb{RP}^{\\infty} : a`` 0 at position `j` is the degeneracy bit `j - 1`, a 1 a nondegenerate position.
"""
function z2_bar_abstract_simplex(bar::AbstractVector{<:Integer})
    degeneracy = 0; g = 0
    for (j, k) in enumerate(bar)
        k == 0 ? (degeneracy |= 1 << (j - 1)) : (g += 1)
    end
    return AbstractSimplex{Int}(degeneracy, g)
end
z2_abstract_simplex_bar(a::AbstractSimplex{Int}) = Int[(a.degeneracy >> j) & 1 == 1 ? 0 : 1 for j in 0:count_ones(a.degeneracy) + a.geometric_simplex - 1]

# ---- K(Z/m, 1) as the bar construction of the cyclic group: the simplicial group ------------------------------------------------------

"""
    cyclic_group_set(m) -> SimplicialSet{EMZ1Generator}
    k_g_1_group(m) -> SimplicialGroup{EMZ1Generator}

The nerve ``K(\\mathbb{Z}/m, 1)`` of the cyclic group of order ``m \\ge 2`` (elements `0, ..., m - 1`, identity 0, `t = 1` the generator): the generators of
dimension `n` are the bars `(g_1, ..., g_n)` of nonzero elements, in lexicographic order (it is effective: `(m - 1)^n` of them); the
faces are those of K(Z,1) with the sum taken mod `m`; the product is the sum of bars mod `m`, the inverse the negative mod `m`.
The group is given by its order only (there is no separate group object).
"""
function cyclic_group_set(m::Integer)
    m >= 2 || throw(ArgumentError("cyclic_group_set: the order $m should be at least 2"))
    face = function (i, n, bar::EMZ1Generator)
        i == 0 && return AbstractSimplex{EMZ1Generator}(0, bar[2:end])
        i == n && return AbstractSimplex{EMZ1Generator}(0, bar[1:end - 1])
        s = mod(bar[i] + bar[i + 1], m)
        s == 0 && return AbstractSimplex{EMZ1Generator}(1 << (i - 1), vcat(bar[1:i - 1], bar[i + 2:end]))
        return AbstractSimplex{EMZ1Generator}(0, vcat(bar[1:i - 1], [s], bar[i + 2:end]))
    end
    memo = Dict{Int,Vector{EMZ1Generator}}(); lk = ReentrantLock()
    basis = n -> n < 0 ? EMZ1Generator[] : n == 0 ? EMZ1Generator[Int[]] :
                 cached(() -> vec(EMZ1Generator[collect(t) for t in Iterators.product(ntuple(_ -> 1:m - 1, n)...)]), memo, Int(n), lk)
    return simplicial_set(EMZ1Generator; face = face, basis = basis, lt = isless, base_point = Int[], name = "K(Z/$m,1)")
end

function k_g_1_group(m::Integer)
    set = cyclic_group_set(m)
    group_multiplication = function (n, c::ProductSimplex{EMZ1Generator,EMZ1Generator})
        p1 = 1; p2 = 1; degeneracy = 0; out = Int[]
        for idx in 1:n
            b1 = (c.degeneracy1 >> (idx - 1)) & 1; b2 = (c.degeneracy2 >> (idx - 1)) & 1
            item = if b1 == 0 && b2 == 0
                s = mod(c.g1[p1] + c.g2[p2], m); p1 += 1; p2 += 1; s
            elseif b1 == 0
                p1 += 1; c.g1[p1 - 1]
            elseif b2 == 0
                p2 += 1; c.g2[p2 - 1]
            else
                0
            end
            item == 0 ? (degeneracy |= 1 << (idx - 1)) : push!(out, item)
        end
        return AbstractSimplex{EMZ1Generator}(degeneracy, out)
    end
    grin = (n, bar::EMZ1Generator) -> AbstractSimplex{EMZ1Generator}(0, Int[mod(-g, m) for g in bar])
    return simplicial_group(set, group_multiplication; grin = grin, name = "K(Z/$m,1)")
end

"""
    g_bar_abstract_simplex(m, bar) -> AbstractSimplex{EMZ1Generator}
    g_abstract_simplex_bar(a) -> Vector{Int}

Between lists of elements of ``\\mathbb{Z}/m`` (zeros allowed) and abstract simplices of ``K(\\mathbb{Z}/m, 1): a`` 0 at position `j` is the degeneracy bit `j - 1`
(the same as `z_bar_abstract_simplex`, which does not look at the group).
"""
g_bar_abstract_simplex(m::Integer, bar::AbstractVector{<:Integer}) = z_bar_abstract_simplex(Int[mod(g, m) for g in bar])
g_abstract_simplex_bar(a::AbstractSimplex) = z_abstract_simplex_bar(a)

# ---- the algebra of a simplicial group --------------------------------------------------------------------------------------------------

"""
    group_algebra(K) -> Algebra

The algebra `C(K)` of the simplicial group of `K::EMSpace`: the product is `aprd = group_multiplication_* EML`, the chain map of the group product after the
shuffle map of Eilenberg-Zilber, on `C(K) (x) C(K)`.
"""
function group_algebra(K::EMSpace{G}) where {G}
    set = K.group.set
    pc = product_complexes(set, set; CX = K.chains, CY = K.chains, effective = false)
    aprd = compose(simplicial_morphism_chain_map(K.group.group_multiplication, pc.CP, K.chains), eml(pc))
    return Algebra{G}("algebra($(K.name))", K.chains, pc.TP, aprd)
end

"""
    bar_data(K) -> NamedTuple

`(A, VB, B)`: the algebra `C(K)`, its vertical bar `VB = vertical_bar(K.chains)` and the bar construction `B = bar(A, VB)`, built once per space
(the effective homology of `W(K)` composes equivalences that must share the graded module of `B`).
"""
function bar_data(K::EMSpace)
    return cached(K.cache, :bar_data, SHARED_LOCK) do
        A = group_algebra(K)
        VB = vertical_bar(K.chains)
        (A = A, VB = VB, B = bar(A, VB))
    end
end
