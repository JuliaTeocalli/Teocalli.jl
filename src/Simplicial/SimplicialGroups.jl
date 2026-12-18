# SPDX-License-Identifier: GPL-3.0-or-later
# Simplicial groups: the minimal structure that twisted Cartesian products and the Eilenberg-MacLane spaces K(pi, n) need.
# Method: a simplicial set with a product and an inverse given as simplicial morphisms G x G -> G and G -> G; ref: May, Simplicial Objects
# in Algebraic Topology, Section 17.
#
# A simplicial group is a simplicial set with a base point (the unit: the vertex, fully degenerated in every dimension), a product
# `group_multiplication`, a simplicial morphism from the Cartesian product `G x G` (its `simplex_rule(m, c)` gives the product of the two components of the
# nondegenerate simplex `c` of dimension `m`, as an `AbstractSimplex`), and optionally an inverse `grin`.
#
# There is no class hierarchy (a simplicial group is not also typed as a Kan complex or a Hopf algebra); `grin` may be absent (the twisted
# products below use only `group_multiplication`); the group laws are checked by `simplicial_group_failures`.

"""
    SimplicialGroup{G}

A simplicial set `set` with a product `group_multiplication: set x set -> set` and an inverse `grin: set -> set` (or `nothing`); the base point of `set`
is the unit.
"""
struct SimplicialGroup{G}
    name::String
    set::SimplicialSet{G}
    group_multiplication::SimplicialMorphism{ProductSimplex{G,G},G}
    grin::Union{Nothing,SimplicialMorphism{G,G}}
end

"""
    simplicial_group(set, group_multiplication; grin = nothing, name = set.name) -> SimplicialGroup

`group_multiplication(m, c)` gives the product of the two components of the nondegenerate simplex `c::ProductSimplex` of dimension `m` of `set x set` as an
`AbstractSimplex`; `grin(m, g)` the inverse of `g`.
"""
function simplicial_group(set::SimplicialSet{G}, group_multiplication::Function; grin::Union{Nothing,Function} = nothing, name::AbstractString = set.name) where {G}
    P = cartesian_product(set, set)
    gm = SimplicialMorphism{ProductSimplex{G,G},G}("grml($(set.name))", P, set, group_multiplication)
    gi = grin === nothing ? nothing : SimplicialMorphism{G,G}("grin($(set.name))", set, set, grin)
    return SimplicialGroup{G}(String(name), set, gm, gi)
end

"""
    a_group_multiplication4(grp, m, a1, a2) -> AbstractSimplex

The product of two abstract simplices of dimension `m`: the pair is made an abstract simplex of `G x G` (common degeneracies moved
out), `group_multiplication` applied to its nondegenerate part, the degeneracies put back.
"""
function a_group_multiplication4(grp::SimplicialGroup{G}, m::Integer, a1::AbstractSimplex{G}, a2::AbstractSimplex{G}) where {G}
    ac = abstract_simplex_acrpr(a1, a2)
    return nondegenerate(ac.degeneracy, grp.group_multiplication.simplex_rule(Int(m) - count_ones(ac.degeneracy), ac.geometric_simplex)::AbstractSimplex{G})
end

"""
    a_grin4(grp, m, a) -> AbstractSimplex

The inverse of an abstract simplex of dimension `m`: `grin` applied to its nondegenerate part, the degeneracies put back.
"""
function a_grin4(grp::SimplicialGroup{G}, m::Integer, a::AbstractSimplex{G}) where {G}
    grp.grin === nothing && throw(ArgumentError("a_grin4: $(grp.name) has no inverse"))
    img = grp.grin.simplex_rule(Int(m) - count_ones(a.degeneracy), a.geometric_simplex)::AbstractSimplex{G}
    return nondegenerate(a.degeneracy, img)
end

"""
    simplicial_group_failures(grp, N; limit = 10) -> Vector{String}

The group laws and the simplicial identities of the product that fail on the nondegenerate simplices of dimensions `0..N` (effective
`grp.set`): `d_i (a b) = d_i a d_i b`, unit laws, associativity, and `a a^-1 = e` if `grin` is given.
"""
function simplicial_group_failures(grp::SimplicialGroup{G}, N::Integer; limit::Int = 10) where {G}
    S = grp.set
    is_effective(S) || throw(ArgumentError("simplicial_group_failures: $(S.name) is not effective"))
    bad = String[]
    note(msg) = (length(bad) < limit && push!(bad, msg); nothing)
    for n in 0:N
        gs = collect(G, S.basis(n))
        e = AbstractSimplex{G}(mask(n), S.base_point)
        mul(a, b) = a_group_multiplication4(grp, n, a, b)
        for a in gs
            A = AbstractSimplex{G}(0, a)
            mul(e, A) == A || note("e a != a for a = $a in dimension $n")
            mul(A, e) == A || note("a e != a for a = $a in dimension $n")
            if grp.grin !== nothing
                mul(A, a_grin4(grp, n, A)) == e || note("a a^-1 != e for a = $a in dimension $n")
            end
            for b in gs
                B = AbstractSimplex{G}(0, b)
                ab = mul(A, B)
                if n >= 1
                    for i in 0:n
                        face(S, i, ab, n) == a_group_multiplication4(grp, n - 1, face(S, i, A, n), face(S, i, B, n)) ||
                            note("d_$i (a b) != d_$i a d_$i b for a = $a, b = $b in dimension $n")
                    end
                end
                for c in gs
                    C = AbstractSimplex{G}(0, c)
                    mul(ab, C) == mul(A, mul(B, C)) || note("(a b) c != a (b c) for a = $a, b = $b, c = $c in dimension $n")
                end
            end
        end
    end
    return bad
end

"""
    group_law_failures(grp, m, simps; abelian = true, limit = 10) -> Vector{String}

The laws that fail on the abstract simplices `simps` (a vector of `AbstractSimplex`, any degeneracies) of dimension `m`: the product and inverse
commute with every face and with every degeneracy (`d_i (a b) = d_i a d_i b`, `s_i (a b) = s_i a s_i b`, likewise for the inverse), unit,
associativity, inverse, and commutativity if `abelian`. For locally effective groups, where `simplicial_group_failures` cannot list
the generators.
"""
function group_law_failures(grp::SimplicialGroup{G}, m::Integer, simps::AbstractVector{AbstractSimplex{G}}; abelian::Bool = true, limit::Int = 10) where {G}
    S = grp.set
    bad = String[]
    note(msg) = (length(bad) < limit && push!(bad, msg); nothing)
    e = AbstractSimplex{G}(mask(m), S.base_point)
    mul(a, b) = a_group_multiplication4(grp, m, a, b)
    inv(a) = a_grin4(grp, m, a)
    for a in simps
        mul(e, a) == a || note("e a != a for a = $a in dimension $m")
        mul(a, e) == a || note("a e != a for a = $a in dimension $m")
        if grp.grin !== nothing
            mul(a, inv(a)) == e || note("a a^-1 != e for a = $a in dimension $m")
        end
        if m >= 1
            for i in 0:m
                grp.grin === nothing || face(S, i, inv(a), m) == a_grin4(grp, m - 1, face(S, i, a, m)) || note("d_$i a^-1 != (d_$i a)^-1 for a = $a in dimension $m")
            end
        end
        for i in 0:m - 1
            grp.grin === nothing || degenerate1(i, inv(a)) == a_grin4(grp, m + 1, degenerate1(i, a)) || note("s_$i a^-1 != (s_$i a)^-1 for a = $a in dimension $m")
        end
        for b in simps
            ab = mul(a, b)
            abelian && (ab == mul(b, a) || note("a b != b a for a = $a, b = $b in dimension $m"))
            for i in 0:m
                m >= 1 && (face(S, i, ab, m) == a_group_multiplication4(grp, m - 1, face(S, i, a, m), face(S, i, b, m)) ||
                           note("d_$i (a b) != d_$i a d_$i b for a = $a, b = $b in dimension $m"))
            end
            for i in 0:m
                degenerate1(i, ab) == a_group_multiplication4(grp, m + 1, degenerate1(i, a), degenerate1(i, b)) || note("s_$i (a b) != s_$i a s_$i b for a = $a, b = $b in dimension $m")
            end
            for c in simps
                mul(ab, c) == mul(a, mul(b, c)) || note("(a b) c != a (b c) for a = $a, b = $b, c = $c in dimension $m")
            end
        end
    end
    return bad
end
