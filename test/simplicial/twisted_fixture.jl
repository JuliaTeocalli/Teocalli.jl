# SPDX-License-Identifier: GPL-3.0-or-later
# Test fixture (not part of src/): the bar construction B(Z/p) as a simplicial abelian group, and twisting operators into it.
# Method: bar construction of a discrete abelian group; ref: May, Simplicial Objects in Algebraic Topology, section 21.
# An n-simplex is (a_1, ..., a_n) in (Z/p)^n: d_0 drops a_1, d_i (0 < i < n) replaces a_i, a_{i+1} by a_i + a_{i+1}, d_n drops a_n,
# s_i inserts 0 after a_i; a simplex is nondegenerate iff every a_j != 0, and a 0 at position j is the degeneracy eta_{j-1} (bit j - 1).
# The generator of a nondegenerate n-simplex is the integer sum_j a_j p^(j-1) (the dimension is always passed alongside).
using Teocalli
using Teocalli: AbstractSimplex, SimplicialSet, simplicial_set, simplicial_group, ProductSimplex, mask, fibration, tw_a_simplex_rule3

digits_of(code::Integer, n::Integer, p::Integer) = [(code ÷ p^(j - 1)) % p for j in 1:n]
code_of(ds, p::Integer) = sum((d * p^(j - 1) for (j, d) in enumerate(ds)); init = 0)

"The abstract simplex with the digit tuple `ds`: the zeros become degeneracies, the rest the generator."
function normalize_bar(ds::AbstractVector{<:Integer}, p::Integer)
    degeneracy = 0
    for (j, d) in enumerate(ds)
        d == 0 && (degeneracy |= 1 << (j - 1))
    end
    return AbstractSimplex{Int}(degeneracy, code_of(filter(!iszero, ds), p))
end

"The digit tuple of length `m` of the abstract simplex `(degeneracy, g)` of dimension `m`."
function expand_bar(a::AbstractSimplex{Int}, m::Integer, p::Integer)
    nd = digits_of(a.geometric_simplex, m - count_ones(a.degeneracy), p)
    out = zeros(Int, m); k = 1
    for j in 1:m
        if (a.degeneracy >> (j - 1)) & 1 == 0
            out[j] = nd[k]; k += 1
        end
    end
    return out
end

function bar_face(p::Integer)
    return function (i, m, g)
        a = digits_of(g, m, p)
        b = i == 0 ? a[2:end] : i == m ? a[1:m - 1] : vcat(a[1:i - 1], [(a[i] + a[i + 1]) % p], a[i + 2:end])
        return normalize_bar(b, p)
    end
end

function bar_basis(p::Integer)
    return n -> n == 0 ? [0] : [code_of(ds, p) for ds in Iterators.product(ntuple(_ -> 1:p - 1, n)...)] |> vec |> sort
end

"B(Z/p) with the componentwise sum and the negative."
function bar_group(p::Integer)
    set = simplicial_set(Int; face = bar_face(p), basis = bar_basis(p), base_point = 0, name = "B(Z/$p)")
    group_multiplication = (m, c) -> normalize_bar(mod.(expand_bar(AbstractSimplex{Int}(c.degeneracy1, c.g1), m, p) .+ expand_bar(AbstractSimplex{Int}(c.degeneracy2, c.g2), m, p), p), p)
    grin = (m, g) -> normalize_bar(mod.(.-digits_of(g, m, p), p), p)
    return simplicial_group(set, group_multiplication; grin = grin, name = "B(Z/$p)")
end

"The twisting operator of the 2-sphere into B(Z/p) with tau(S_2) = the 1-simplex (a)."
sphere_twist(a::Integer) = (m, g) -> m == 2 ? AbstractSimplex{Int}(0, a) : error("twisting of the sphere asked in dimension $m")

"The twisting of a product B1 x B2 by the pullback of `tau1` along the first projection: tau1 of the first component, as tw_a_simplex_rule3 extends it."
pullback_twist(tau1::Teocalli.SimplicialMorphism{G,H}, base_point) where {G,H} = (m, c) -> tw_a_simplex_rule3(tau1, m, AbstractSimplex{G}(c.degeneracy1, c.g1), base_point)
