# SPDX-License-Identifier: GPL-3.0-or-later
# Edge-path presentation of pi_1 from a spanning forest of the 1-skeleton.

"""
Name and version of the construction of the edge-path presentation in `edge_path_presentations`. Certificates store it. Change it
whenever the spanning tree, the generator numbering, the relators or their order change, so that an old certificate fails loudly
instead of replaying against a different presentation.
"""
const EDGEPATH_CONSTRUCTION = "teocalli-edge-path/1: BFS spanning forest from the smallest vertex of each component, neighbours ascending; generators = non-tree edges (u<v) in lexicographic order; relators = triangles a<b<c in lexicographic order, e(ab) e(bc) e(ac)^-1, tree edges deleted, then cyclic reduction, empty and duplicate relators dropped"

"""
    Component

One connected component of the complex: its vertices, the non-tree edges (generator k is `gens[k]`, the edge (u, v), u < v,
read as the path u → v), and the edge-path presentation on those generators.
"""
struct Component
    vertices::Vector{Int}
    gens::Vector{Tuple{Int,Int}}
    presentation::Presentation
end

"""
    edge_path_presentations(facets; deadline = Inf) -> Vector{Component}

Components of the complex spanned by `facets`, ordered by smallest vertex. In each: a spanning tree by breadth-first search
from the smallest vertex (neighbours ascending); generators are the non-tree edges in lexicographic order; each triangle
a < b < c gives the relator e(ab) e(bc) e(ac)^-1 with tree edges deleted. Only the 2-skeleton matters for ``\\pi_{1}``.
Deterministic: the construction is `EDGEPATH_CONSTRUCTION`, which a certificate names and whose result it pins by a hash.

**Method.** Edge-path group of a simplicial complex.

**Reference.** Spanier, Algebraic Topology, 3.6.
"""
function edge_path_presentations(facets::AbstractVector{<:AbstractVector{<:Integer}}; deadline::Float64 = Inf)
    edges = Set{Tuple{Int,Int}}(); tris = Set{NTuple{3,Int}}(); verts = Set{Int}()
    for (k, f) in enumerate(facets)
        k % 1024 == 0 && time() > deadline && throw(DeadlineExceeded("edge-path presentation (facets)"))
        s = sort(unique(Int.(f)))
        isempty(s) && throw(ArgumentError("empty facet"))
        union!(verts, s)
        n = length(s)
        for a in 1:n, b in a + 1:n
            push!(edges, (s[a], s[b]))
            for c in b + 1:n
                push!(tris, (s[a], s[b], s[c]))
            end
        end
    end
    vlist = sort!(collect(verts))
    adj = Dict(v => Int[] for v in vlist)
    for (u, v) in edges
        push!(adj[u], v); push!(adj[v], u)
    end
    foreach(sort!, values(adj))
    comp = Dict{Int,Int}(); tree = Set{Tuple{Int,Int}}(); comps = Vector{Int}[]
    for v0 in vlist
        haskey(comp, v0) && continue
        id = length(comps) + 1
        members = [v0]; comp[v0] = id
        head = 1
        while head <= length(members)
            u = members[head]; head += 1
            for v in adj[u]
                haskey(comp, v) && continue
                comp[v] = id; push!(members, v)
                push!(tree, (min(u, v), max(u, v)))
            end
        end
        push!(comps, sort!(members))
    end
    genid = Dict{Tuple{Int,Int},Int}(); gens = [Tuple{Int,Int}[] for _ in comps]
    for e in sort!(collect(edges))
        e in tree && continue
        c = comp[e[1]]
        push!(gens[c], e); genid[e] = length(gens[c])
    end
    rels = [Word[] for _ in comps]
    label(a, b) = (e = (a, b); haskey(genid, e) ? Int32[genid[e]] : Int32[])
    time() > deadline && throw(DeadlineExceeded("edge-path presentation (relators)"))
    for (k, t) in enumerate(sort!(collect(tris)))
        k % 65536 == 0 && time() > deadline && throw(DeadlineExceeded("edge-path presentation (relators)"))
        a, b, c = t
        w = vcat(label(a, b), label(b, c), inverse(label(a, c)))
        push!(rels[comp[a]], w)
    end
    return [Component(comps[k], gens[k], Presentation(length(gens[k]), rels[k])) for k in eachindex(comps)]
end
