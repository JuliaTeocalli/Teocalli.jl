# SPDX-License-Identifier: GPL-3.0-or-later
# Products of simplicial groups and of Eilenberg-MacLane spaces: the fibre of the one-stage kill of a whole homotopy group,
# K(pi_k, k - 1) = K(Z, k - 1)^r x prod K(Z/m_i, k - 1).
# Method: the componentwise product of simplicial groups, its twisting function and its effective homology from the Eilenberg-Zilber reduction
# and the tensor product of the factors' effective homology;
# ref: May, Simplicial Objects in Algebraic Topology, Section 17 (the product of simplicial groups), Section 18 (twisted Cartesian products) and
# Section 23 (K(pi, n) as a simplicial abelian group; K(pi x pi', n) = K(pi, n) x K(pi', n)).
# The whole group pi_k is killed by one fibration (rather than one cyclic summand per fibration), so the fibre is a product of simplicial
# groups; the Cartesian product of simplicial sets alone does not carry the group structure. The effective homology of the product is that
# of the Cartesian product of simplicial sets (Eilenberg-Zilber reduction).
#
# The factors of a product of several K's form a binary tree whose left subtree has the largest power of two below the number of leaves, so that
# the types `ProductSimplex{ProductSimplex{..}, ProductSimplex{..}}` of the generators have few distinct shapes (r = 22 leaves of one type give 5 shapes, not 21).

"""
    split_abstract_simplex(a) -> (AbstractSimplex, AbstractSimplex)

The two components of an abstract simplex of a product `X x Y` as abstract simplices of `X` and `Y` of the same dimension: the operator of `a` is
composed with each component's own.
"""
split_abstract_simplex(a::AbstractSimplex{ProductSimplex{G,H}}) where {G,H} =
    (nondegenerate(a.degeneracy, AbstractSimplex{G}(a.geometric_simplex.degeneracy1, a.geometric_simplex.g1)), nondegenerate(a.degeneracy, AbstractSimplex{H}(a.geometric_simplex.degeneracy2, a.geometric_simplex.g2)))

"""
    product_group(pc, G1, G2) -> SimplicialGroup

The simplicial group `G1 x G2` on the set `pc.P` of the product complexes `pc = product_complexes(G1.set, G2.set)`: the product and the inverse act
componentwise (`a_group_multiplication4`, `a_grin4` of the factors). The inverse is present only if both factors have one.

**Method.** Componentwise product.

**Reference.** May, Simplicial Objects in Algebraic Topology, Section 17.
"""
function product_group(pc::ProductComplexes{A,B}, G1::SimplicialGroup{A}, G2::SimplicialGroup{B}) where {A,B}
    (pc.X === G1.set && pc.Y === G2.set) ||
        throw(ArgumentError("product_group: the product complexes are not those of the sets of $(G1.name) and $(G2.name)"))
    T = ProductSimplex{A,B}
    group_multiplication = function (m::Integer, c)
        a1, b1 = split_abstract_simplex(AbstractSimplex{T}(c.degeneracy1, c.g1))
        a2, b2 = split_abstract_simplex(AbstractSimplex{T}(c.degeneracy2, c.g2))
        return abstract_simplex_acrpr(a_group_multiplication4(G1, m, a1, a2), a_group_multiplication4(G2, m, b1, b2))
    end
    grin = (G1.grin === nothing || G2.grin === nothing) ? nothing :
        function (m::Integer, p)
            return abstract_simplex_acrpr(a_grin4(G1, m, AbstractSimplex{A}(p.degeneracy1, p.g1)), a_grin4(G2, m, AbstractSimplex{B}(p.degeneracy2, p.g2)))
        end
    return simplicial_group(pc.P, group_multiplication; grin, name = "$(G1.name)x$(G2.name)")
end

"""
    FibreProduct{G}

A product of two or more Eilenberg-MacLane spaces ``K(\\pi_{i}, n)`` as a simplicial group `group` with its chain complex `chains` and an effective homology
`effective_equivalence: C <= T => R` (left bottom `chains`), the fields of `EMSpace` that the fibrations use. `moduli` lists the ``\\pi_{i}`` (0 for Z, m for ``\\mathbb{Z}/m``) in order of the
leaves, `n` is the common dimension.
"""
struct FibreProduct{G}
    name::String
    moduli::Vector{Int}
    n::Int
    group::SimplicialGroup{G}
    chains::ChainComplex{G}
    effective_equivalence::Equivalence
end

"The moduli of the factors of a `KSpace` or a `FibreProduct`."
fibre_moduli(K::EMSpace) = [K.pi]
fibre_moduli(F::FibreProduct) = F.moduli

"""
    fibre_product(K1, K2) -> FibreProduct

`K1 x K2` for spaces (`EMSpace` or `FibreProduct`) of the same dimension, with the product group and the effective homology
`cartesian_product_effective_homology(pc, K1.effective_equivalence, K2.effective_equivalence)`.

**Method.** Product of simplicial groups, Eilenberg-Zilber and the tensor product of the factors' effective_equivalence.

**Reference.** May, Section 17 and 23.
"""
function fibre_product(K1::Union{EMSpace{A},FibreProduct{A}}, K2::Union{EMSpace{B},FibreProduct{B}}) where {A,B}
    K1.n == K2.n || throw(ArgumentError("fibre_product: the dimensions $(K1.n) and $(K2.n) differ"))
    pc = product_complexes(K1.group.set, K2.group.set; CX = K1.chains, CY = K2.chains)
    G = product_group(pc, K1.group, K2.group)
    E = cartesian_product_effective_homology(pc, K1.effective_equivalence, K2.effective_equivalence)
    E.left_complex === pc.CP || throw(ErrorException("fibre_product: the left bottom of the effective homology is not the chain complex of the product"))
    return FibreProduct{ProductSimplex{A,B}}("($(K1.name)x$(K2.name))", vcat(fibre_moduli(K1), fibre_moduli(K2)), K1.n, G, pc.CP, E)
end

# the number of leaves of the left subtree: the largest power of two below `len` (len >= 2)
split_size(len::Integer) = 1 << (Base.top_set_bit(len - 1) - 1)

"""
    fibre_space(Ks) -> EMSpace or FibreProduct

The product of the spaces `Ks` (one element: that element) as a balanced binary tree (see the header).
"""
function fibre_space(Ks::AbstractVector)
    isempty(Ks) && throw(ArgumentError("fibre_space: no factors"))
    length(Ks) == 1 && return Ks[1]
    k = split_size(length(Ks))
    return fibre_product(fibre_space(Ks[1:k]), fibre_space(Ks[k + 1:end]))
end

const FIBRE_SPACES = Dict{Tuple{Vector{Int},Int},Any}()
"""
    fibre_kspace(moduli, n) -> EMSpace or FibreProduct

``K(\\pi_{1}, n)`` x ... x ``K(\\pi_{s}, n)`` for `moduli = [m_1, .., m_s]` (0 for Z), shared between kills. Equal sub-products are not rebuilt.
"""
function fibre_kspace(moduli::AbstractVector{<:Integer}, n::Integer)
    key = (Int[moduli...], Int(n))
    return get!(FIBRE_SPACES, key) do
        length(moduli) == 1 && return kspace(moduli[1], n)
        k = split_size(length(moduli))
        fibre_product(fibre_kspace(moduli[1:k], n), fibre_kspace(moduli[k + 1:end], n))
    end
end

"""
    product_simplex_rule(simplex_rules) -> Function

The twisting function into the product from the twisting functions `simplex_rules` of the factors (`(d, g) -> AbstractSimplex` of dimension `d - 1`), in the same tree order as
`fibre_space`: the componentwise product of the factors' values (`abstract_simplex_acrpr`). A twisting function in each component is one in the product.
"""
function product_simplex_rule(simplex_rules::AbstractVector)
    length(simplex_rules) == 1 && return simplex_rules[1]
    k = split_size(length(simplex_rules))
    f1 = product_simplex_rule(simplex_rules[1:k]); f2 = product_simplex_rule(simplex_rules[k + 1:end])
    return (d, g) -> abstract_simplex_acrpr(f1(d, g), f2(d, g))
end
