# SPDX-License-Identifier: GPL-3.0-or-later
# Constructed complexes with finite fundamental group for the tests of universal covers (nothing is read from outside the package). Each builder returns the maximal faces of a simplicial complex.
#
# - `rp_facets(n)`: RP^n, the quotient of the barycentric subdivision of the boundary of the (n+1)-dimensional cross-polytope by the antipodal map.
# - `lens_facets(p, q)`: the lens space L(p, q), the quotient of the barycentric subdivision of the join of two cycles C_{2p} * C_{2p} (a triangulation of S^3) by the free action
#   (z_1, z_2) -> (e^(2 pi i / p) z_1, e^(2 pi i q / p) z_2), which rotates the first cycle (m = 2p vertices) by 2 vertices and the second by 2q.
# - `presentation_facets(rels)`: a simplicial 2-complex with the fundamental group <x_1..x_k | rels>: a vertex 0 with a triangle loop through (x, 1), (x, 2) for each generator, and for each
#   relator a disk (an annulus of fresh vertices r_i and a cone over them) glued along the closed walk that spells the word.
# A free simplicial action on a regular complex has a simplicial quotient on the barycentric subdivision (a simplex mapped to itself would have a fixed point); `sd_quotient` asserts the
# properties that make the quotient a covering: |G| times as many chains as classes, distinct vertices in every class of simplices.
using Teocalli

# the maximal chains of faces ("flags") of the facets: for a facet f and an ordering v_1..v_k of its vertices, the faces {v_1} < {v_1, v_2} < ...
function flags_of(facets)
    out = Vector{Vector{Vector{Int}}}()
    for f in facets
        for perm in permutations_of(f)
            push!(out, [sort(perm[1:i]) for i in 1:length(perm)])
        end
    end
    return out
end
permutations_of(v) = length(v) <= 1 ? [copy(v)] : [vcat(v[i], rest) for i in eachindex(v) for rest in permutations_of(v[[j for j in eachindex(v) if j != i]])]

# the quotient of the barycentric subdivision of `facets` by the group of vertex maps `acts` (the identity among them, each a Dict vertex -> vertex)
function sd_quotient(facets, acts)
    G = length(acts)
    flags = flags_of(facets)
    image(act, face) = sort([act[v] for v in face])
    canon = Dict{Vector{Int},Vector{Int}}()
    rep(face) = get!(canon, face) do
        minimum(image(a, face) for a in acts)
    end
    classid = Dict{Vector{Int},Int}()
    cid(face) = get!(classid, rep(face), length(classid) + 1)
    quotient = Set{Vector{Int}}()
    for fl in flags
        ids = [cid(face) for face in fl]
        length(unique(ids)) == length(ids) || error("sd_quotient: two vertices of a simplex are in one orbit (the action is not free on this complex)")
        push!(quotient, sort(ids))
    end
    length(quotient) * G == length(flags) || error("sd_quotient: $(length(quotient)) classes of chains, $(length(flags)) chains, group of order $G: not a covering")
    return sort!(collect(quotient))
end

function rp_facets(n::Integer)
    n >= 1 || throw(ArgumentError("rp_facets: n >= 1"))
    d = n + 1
    facets = [sort([i + (s[i] ? 0 : d) for i in 1:d]) for s in Iterators.product(ntuple(_ -> (true, false), d)...)]
    anti = Dict(v => (v <= d ? v + d : v - d) for v in 1:2d)
    return sd_quotient(vec(facets), [Dict(v => v for v in 1:2d), anti])
end

function lens_facets(p::Integer, q::Integer)
    m = 2p                                   # rotations by 2 and 2q vertices: no two vertices of a simplex are in one orbit, which the quotient of the subdivision needs
    sa, sb = 2, (2q) % m
    a(i) = mod(i, m) + 1
    b(j) = m + mod(j, m) + 1
    facets = sort!(unique(sort([a(i), a(i + 1), b(j), b(j + 1)]) for i in 0:m - 1 for j in 0:m - 1))
    acts = [Dict(vcat([a(i) => a(i + t * sa) for i in 0:m - 1], [b(j) => b(j + t * sb) for j in 0:m - 1])) for t in 0:p - 1]
    return sd_quotient(facets, acts)
end

# relators as lists of nonzero integers (generator x > 0 or its inverse -x), generators 1..k
function presentation_facets(rels, k::Integer = maximum(abs, Iterators.flatten(rels)))
    next = Ref(0)
    vid = Dict{Any,Int}()
    v(key) = get!(vid, key) do
        next[] += 1
    end
    base = v(:base)
    out = Vector{Vector{Int}}()
    used = Set{Int}()
    for (j, w) in enumerate(rels)
        walk = Any[]                                           # the closed walk spelling the word, as vertex keys (the base point first, once per letter)
        for g in w
            x = abs(g)
            push!(used, x)
            append!(walk, g > 0 ? [:base, (:gen, x, 1), (:gen, x, 2)] : [:base, (:gen, x, 2), (:gen, x, 1)])
        end
        L = length(walk)
        for i in 1:L
            i2 = mod1(i + 1, L)
            r(i) = v((:ring, j, mod1(i, L)))
            push!(out, sort([v(walk[i]), v(walk[i2]), r(i)]))
            push!(out, sort([v(walk[i2]), r(i), r(i + 1)]))
            push!(out, sort([v((:center, j)), r(i), r(i + 1)]))
        end
    end
    for x in 1:k
        x in used && continue
        append!(out, [sort([base, v((:gen, x, 1))]), sort([v((:gen, x, 1)), v((:gen, x, 2))]), sort([v((:gen, x, 2)), base])])
    end
    return sort!(unique(out))
end

# the cycle of n vertices (a circle) and the boundary of the (d+1)-dimensional cross-polytope (a sphere S^d)
cycle_facets(n) = [sort([i, mod1(i + 1, n)]) for i in 1:n]
sphere_facets(d) = [sort([i + (s[i] ? 0 : d + 1) for i in 1:d + 1]) for s in Iterators.product(ntuple(_ -> (true, false), d + 1)...)] |> vec

# shared by test/covers.jl and test/cover_homotopy.jl
using Teocalli: AbelianGroup, face_counts, space_homology, facet_space
const Z0 = AbelianGroup(0, Int[])
const Z1 = AbelianGroup(1, Int[])
chi(facets) = sum((-1)^(d - 1) * c for (d, c) in enumerate(face_counts(facets)))
homology_of(facets, n) = space_homology(facet_space(facets), n)
