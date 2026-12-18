# SPDX-License-Identifier: GPL-3.0-or-later
# The checker of a coset table. It shares no code with the enumerator (ToddCoxeter.jl) or with the presentations (Presentation.jl, FiniteGroups.jl, Gate.jl):
# it uses Base only, its helpers are named cc_*, and test/coset_tables.jl parses this file and fails if a name defined in those files occurs in it.
# A table is an N x k matrix: column x is the action of generator x on the cosets 1..N (the inverse generator acts by the inverse permutation); a relator is a
# vector of signed generator numbers.

"""
    CosetCertificate

What `check_coset_table` found. `ok` is true when every property that was checked holds; `failure` names the first that does not. `closed`: every entry is a coset
and every column a permutation; `relators`: every relator fixes every coset; `transitive`: every coset is reached from coset 1; `regular`: the action is the regular
action of a group of order N (`nothing` when N exceeds `regular_max`, so it was not checked).
"""
struct CosetCertificate
    ok::Bool
    order::Int
    generators::Int
    closed::Bool
    relators::Bool
    transitive::Bool
    regular::Union{Nothing,Bool}
    failure::String
end

# the inverse of every column, or nothing if some column is not a permutation of 1..N
function cc_inverse_columns(table::AbstractMatrix{<:Integer})
    N, k = size(table)
    inv = Matrix{Int}(undef, N, k)
    for x in 1:k
        seen = falses(N)
        for c in 1:N
            t = table[c, x]
            (1 <= t <= N) || return nothing
            seen[t] && return nothing
            seen[t] = true
            inv[t, x] = c
        end
    end
    return inv
end

# the image of coset c under the letter g (g > 0 the generator, g < 0 its inverse)
@inline cc_step(table, inv, c::Int, g::Integer) = g > 0 ? Int(table[c, g]) : inv[c, -g]

# cc_propagate: the map d -> (the coset reached from `d` by the same path as coset 1 reaches c), defined by breadth-first search from 1 over the letters; it returns
# the map as a vector, or nothing if two paths to one coset lead to different images (the map is not well defined)
function cc_propagate(table, inv, d::Int)
    N, k = size(table)
    img = zeros(Int, N); img[1] = d
    queue = Int[1]; head = 1
    while head <= length(queue)
        c = queue[head]; head += 1
        for x in 1:k, s in (1, -1)
            c2 = cc_step(table, inv, c, s * x)
            d2 = cc_step(table, inv, img[c], s * x)
            if img[c2] == 0
                img[c2] = d2; push!(queue, c2)
            elseif img[c2] != d2
                return nothing
            end
        end
    end
    return img
end

"""
    deck_map(table, d) -> Vector{Int} or nothing

The permutation `phi` of the cosets with `phi[1] = d` that commutes with every column, i.e. the right multiplication that sends the identity coset to `d`:
`phi[c] = d * w` for any word `w` with `1 * w = c`. `nothing` if there is none (the action is not regular, or the table is not closed or not transitive).

**Method.** Centralizer of a transitive permutation group, by propagation from a point.

**Reference.** Holt-Eick-O'Brien, Handbook of CGT, 4.1 (regular actions, Lemma on centralizers).
"""
function deck_map(table::AbstractMatrix{<:Integer}, d::Integer)
    inv = cc_inverse_columns(table)
    inv === nothing && return nothing
    size(table, 1) >= 1 && 1 <= d <= size(table, 1) || return nothing
    img = cc_propagate(table, inv, Int(d))
    (img === nothing || any(==(0), img)) && return nothing
    return img
end

"""
    check_coset_table(table, relators; regular_max = 5000) -> CosetCertificate

Check a coset table `table` (N x k) against the relators of a presentation on ``x_{1}``..``x_{k}``:
- **closed**: every entry is in 1..N and every column is a permutation, so the generators act on the N cosets;
- **relators**: every relator, read from every coset, returns to it, so the action is one of the group G of the presentation;
- **transitive**: breadth-first search from coset 1 over the generators and their inverses reaches all N cosets, so the stabilizer H of coset 1 has index N in G;
- **regular**: for every coset d there is a map of the cosets that sends 1 to d and commutes with every column (`deck_map`). The group of these maps is then
  of order N and acts simply transitively, which makes H normal in G (the normalizer of H in G has index N / N = 1): G/H is a group of order N acting regularly.
  It is skipped (`regular = nothing`) when N exceeds `regular_max`, since it costs ``N^{2}`` k steps.

What this proves, and what it does not: G has a normal subgroup H of index N. That H is trivial, that is, |G| = N, is not in the table: it is what
`universal_cover` proves by running the ``\\pi_{1}`` gate on the cover that belongs to H (a connected N-sheeted regular cover with trivial ``\\pi_{1}`` has H = 1).
Reports the first failure in `failure`; it never throws on a bad table.

**Method.** Verification of a coset table by direct evaluation.

**Reference.** Holt-Eick-O'Brien, Handbook of CGT, 5.1 (a complete coset table is a transitive permutation representation of the group) and 4.1 (regular action iff the centralizer is transitive).
"""
function check_coset_table(table::AbstractMatrix{<:Integer}, relators::AbstractVector; regular_max::Integer = 5000)
    N, k = size(table)
    fail(msg; closed = false, rel = false, trans = false, reg = nothing) = CosetCertificate(false, N, k, closed, rel, trans, reg, msg)
    N >= 1 || return fail("the table has no cosets")
    inv = cc_inverse_columns(table)
    inv === nothing && return fail("not closed: an entry is not a coset or a column is not a permutation")
    for (i, w) in enumerate(relators), g in w
        (g != 0 && abs(g) <= k) || return fail("relator $i uses the generator $g, but the table has $k columns"; closed = true)
    end
    for (i, w) in enumerate(relators), c in 1:N
        e = c
        for g in w
            e = cc_step(table, inv, e, g)
        end
        e == c || return fail("relator $i does not fix coset $c (it goes to $e)"; closed = true)
    end
    seen = falses(N); seen[1] = true
    queue = Int[1]; head = 1
    while head <= length(queue)
        c = queue[head]; head += 1
        for x in 1:k, s in (1, -1)
            t = cc_step(table, inv, c, s * x)
            seen[t] || (seen[t] = true; push!(queue, t))
        end
    end
    all(seen) || return fail("not transitive: $(count(seen)) of $N cosets are reached from coset 1"; closed = true, rel = true)
    if N > regular_max
        return CosetCertificate(true, N, k, true, true, true, nothing, "")
    end
    for d in 1:N
        cc_propagate(table, inv, d) === nothing && return fail("not regular: no map commuting with the generators sends coset 1 to coset $d"; closed = true, rel = true, trans = true, reg = false)
    end
    return CosetCertificate(true, N, k, true, true, true, true, "")
end

function Base.show(io::IO, ::MIME"text/plain", c::CosetCertificate)
    print(io, "coset table certificate: ", c.ok ? "ok" : "FAILED (" * c.failure * ")", "; order ", c.order, ", ", c.generators, " generators; closed ", c.closed, ", relators ", c.relators,
          ", transitive ", c.transitive, ", regular ", c.regular === nothing ? "not checked" : c.regular)
end
Base.show(io::IO, c::CosetCertificate) = print(io, "CosetCertificate(", c.ok ? "ok" : "failed", ", order ", c.order, ")")
