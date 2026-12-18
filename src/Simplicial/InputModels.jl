# SPDX-License-Identifier: GPL-3.0-or-later
# Input models of a simplicial complex K: the raw simplicial set, the one-vertex `reduce` model, and the quotient by a large
# contractible subcomplex.
# Method: the greedy contractible subcomplex of Sage 10.3, `SimplicialComplex._contractible_subcomplex` and `_enlarge_subcomplex`
# (sage/topology/simplicial_complex.py:3858-3976; Simplex.__init__ :377, SimplicialComplex.__init__ :947 and .__eq__ :1166 for the
# conventions it relies on), then a spanning-tree completion so that every vertex of a component is in the subcomplex; ref for the
# collapse of a contractible subcomplex: Hatcher, Algebraic Topology, Prop. 0.17 (X -> X/A is a homotopy equivalence for a
# contractible subcomplex A) and the simplicial set quotient of Goerss-Jardine, Simplicial Homotopy Theory, I.1.
#
# Sage's greedy, as ported: start with the first facet of K in the order of `str` (Python's tuple representation, so "(0, 1, 10)" sorts
# before "(0, 10, 11)"); repeat passes over the other facets in that order; a facet f joins L at once (and then counts for the next
# facets of the same pass) if its intersection with L is non-empty and either a single simplex or itself equal to its own greedy
# subcomplex (the recursive test of contractibility). The pass loop ends when a pass adds nothing.
#
# Deviations from Sage: (1) inside the recursive test the vertices of an intersection are in ascending order, Sage's are in the
# iteration order of a CPython `set`, which differs only when labels collide modulo the table size (for contiguous labels and
# sorted rows the top-level order is exactly Sage's); (2) the intersections of f with L are found through a
# vertex index (only facets of L sharing a vertex with f can meet it), the same maximal faces as Sage's loop over all of L; (3) one
# greedy per connected component, with one base vertex each (Sage's construction assumes K connected); (4) the spanning
# completion: edges of K in lexicographic order are added to L whenever exactly one endpoint is in L
# (the new vertex and the edge only, which does not change the homotopy type of L), until nothing is added; Sage leaves such vertices
# in the model, which can then have more than one vertex.
# The `:reduce` model is a spanning forest collapsed: the same counts (one vertex per component, E - V + c edges, all higher cells)
# as Sage's `SimplicialSet(K).reduce()`.

# ---- Sage's greedy ------------------------------------------------------------------------------------------------------------

"Python's `str` of the tuple of a simplex: `(0, 1, 2)`, `(5,)` (the order Sage sorts facets by)."
pystr(v::AbstractVector) = length(v) == 1 ? "($(v[1]),)" : "(" * join(v, ", ") * ")"

function sorted_intersection(a::AbstractVector{Int32}, b::AbstractVector{Int32})
    out = Int32[]; i = j = 1
    while i <= length(a) && j <= length(b)
        if a[i] < b[j]
            i += 1
        elseif a[i] > b[j]
            j += 1
        else
            push!(out, a[i]); i += 1; j += 1
        end
    end
    return out
end

is_face_of(a::AbstractVector{Int32}, b::AbstractVector{Int32}) = length(sorted_intersection(a, b)) == length(a)

"The maximal elements of a list of vertex sets (Sage: the maximality check of `SimplicialComplex.__init__`)."
function maximal_faces(sets::AbstractVector{Vector{Int32}})
    u = unique(sets)
    sort!(u; by = length, rev = true)
    keep = Vector{Int32}[]
    for s in u
        any(k -> is_face_of(s, k), keep) || push!(keep, s)
    end
    return keep
end

"""
    greedy_enlarge(facets, start) -> Vector{Vector{Int32}}

The facets of the subcomplex Sage's `_enlarge_subcomplex` builds from the subcomplex with facets `start` inside the complex with
facets `facets` (all vertex lists ascending), in the order they join.

**Method.** Sage 10.3 `_enlarge_subcomplex`, simplicial_complex.py:3900-3976 (see the header for the deviations).
"""
function greedy_enlarge(facets::AbstractVector{Vector{Int32}}, start::AbstractVector{Vector{Int32}})
    instart = Set(start)
    faces = sort!(Vector{Int32}[f for f in facets if f ∉ instart]; by = pystr)
    new = sort(Vector{Int32}[s for s in start]; by = pystr)
    index = Dict{Int32,Vector{Int}}()
    for (k, f) in enumerate(new), v in f
        push!(get!(index, v, Int[]), k)
    end
    done = false
    while !done
        done = true
        removed = falses(length(faces))
        for (k, f) in enumerate(faces)
            cand = Int[]
            for v in f
                append!(cand, get(index, v, Int[]))
            end
            isempty(cand) && continue
            ints = Vector{Int32}[sorted_intersection(new[a], f) for a in unique!(cand)]
            I = maximal_faces(ints)
            if length(I) == 1 || is_contractible_complex(I)
                push!(new, f)
                for v in f
                    push!(get!(index, v, Int[]), length(new))
                end
                removed[k] = true; done = false
            end
        end
        faces = faces[.!removed]
    end
    return new
end

"""
    contractible_greedy(facets) -> Vector{Vector{Int32}}

The facets of the complex with the given maximal faces that Sage's `_contractible_subcomplex` returns: the greedy enlargement of its
first facet in `str` order.

**Method.** Sage 10.3 `_contractible_subcomplex`, simplicial_complex.py:3858-3898.
"""
function contractible_greedy(facets::AbstractVector{Vector{Int32}})
    isempty(facets) && return Vector{Int32}[]
    f0 = sort(Vector{Int32}[f for f in facets]; by = pystr)[1]
    return greedy_enlarge(facets, [f0])
end

"Sage's test `intersection == intersection._contractible_subcomplex()` for a complex given by its maximal faces."
is_contractible_complex(facets::AbstractVector{Vector{Int32}}) =
    length(facets) == 1 || Set(contractible_greedy(facets)) == Set(facets)

# ---- faces, components, spanning trees -----------------------------------------------------------------------------------------------

"All faces of the complex with the given facets, by dimension: `faces[d + 1]` the sorted (lexicographic) vertex lists of the d-simplices."
function all_faces(facets::AbstractVector{Vector{Int32}})
    top = maximum(length, facets) - 1
    sets = [Set{Vector{Int32}}() for _ in 0:top]
    for f in facets
        m = length(f)
        for msk in 1:(1 << m) - 1
            s = Int32[f[i] for i in 1:m if (msk >> (i - 1)) & 1 == 1]
            push!(sets[length(s)], s)
        end
    end
    return [sort!(collect(S)) for S in sets]
end

"The connected components of the complex, as lists of facets (in the given order) and sorted vertex lists."
function components(facets::AbstractVector{Vector{Int32}})
    parent = Dict{Int32,Int32}()
    find(x) = (while parent[x] != x; parent[x] = parent[parent[x]]; x = parent[x]; end; x)
    for f in facets, v in f
        haskey(parent, v) || (parent[v] = v)
    end
    for f in facets, v in f
        a, b = find(f[1]), find(v)
        a != b && (parent[b] = a)
    end
    groups = Dict{Int32,Tuple{Vector{Vector{Int32}},Set{Int32}}}()
    order = Int32[]
    for f in facets
        r = find(f[1])
        haskey(groups, r) || (groups[r] = (Vector{Int32}[], Set{Int32}()); push!(order, r))
        push!(groups[r][1], f); union!(groups[r][2], f)
    end
    return [(groups[r][1], sort!(collect(groups[r][2]))) for r in order]
end

# a contractible subcomplex L: its vertex set and the set of all its faces
struct Subcomplex
    verts::Set{Int32}
    faces::Set{Vector{Int32}}
end

function closure_of(facets)
    verts = Set{Int32}(); fs = Set{Vector{Int32}}()
    for f in facets
        m = length(f)
        for msk in 1:(1 << m) - 1
            push!(fs, Int32[f[i] for i in 1:m if (msk >> (i - 1)) & 1 == 1])
        end
        union!(verts, f)
    end
    return Subcomplex(verts, fs)
end

"""
    spanning_completion!(L, edges)

Add to `L` the edges (lexicographic order) with exactly one endpoint in `L`, with the new vertex, until nothing is added: afterwards `L`
contains every vertex of its component and is still homotopy equivalent to what it was. (Method: attaching a vertex along an edge,
Hatcher Prop. 0.17.)
"""
function spanning_completion!(L::Subcomplex, edges::AbstractVector{Vector{Int32}})
    changed = true
    while changed
        changed = false
        for e in edges
            (e[1] in L.verts) == (e[2] in L.verts) && continue
            push!(L.verts, e[1]); push!(L.verts, e[2])
            push!(L.faces, e); push!(L.faces, Int32[e[1]]); push!(L.faces, Int32[e[2]])
            changed = true
        end
    end
    return L
end

# ---- the quotient model --------------------------------------------------------------------------------------------------------------

"What `quotient_model` remembers about the simplices of K behind the generators of the model (for `quotient_map`)."
struct ModelInfo
    kind::Symbol
    cells::Vector{Vector{Vector{Int32}}}               # cells[d + 1][g]: the simplex of K (empty for a base vertex)
    idx::Vector{Dict{Vector{Int32},Int32}}             # simplex of K -> generator
    lset::Set{Vector{Int32}}                           # the collapsed faces
    base_of::Dict{Int32,Int32}                         # vertex of a collapsed component -> its base vertex
    nbases::Int
end

"""
    quotient_model(facets, Ls; kind = :quotient, name = "") -> SimplicialSet{Int32}

The simplicial set of the complex with the given facets modulo the disjoint subcomplexes `Ls` (each collapsed to its own base vertex,
numbered `1..length(Ls)`; no `Ls`: the simplicial set of K itself). The nondegenerate simplices are the simplices of K outside the
`Ls` in lexicographic order (and the vertices of K outside the `Ls` after the base vertices); a face lying in some `L` becomes the
base vertex fully degenerated.

**Method.** Quotient of a simplicial set by a subcomplex (Goerss-Jardine, I.1).
"""
function quotient_model(facets::AbstractVector{Vector{Int32}}, Ls::AbstractVector{Subcomplex}; kind::Symbol = :quotient, name::AbstractString = "")
    faces = all_faces(facets)
    top = length(faces) - 1
    lset = Set{Vector{Int32}}(); base_of = Dict{Int32,Int32}()
    for (c, L) in enumerate(Ls)
        union!(lset, L.faces)
        for v in L.verts
            base_of[v] = Int32(c)
        end
    end
    nb = length(Ls)
    cells = [Vector{Vector{Int32}}() for _ in 0:top]
    for _ in 1:nb
        push!(cells[1], Int32[])
    end
    for d in 0:top, s in faces[d + 1]
        s in lset || push!(cells[d + 1], s)
    end
    idx = [Dict{Vector{Int32},Int32}() for _ in 0:top]
    for d in 0:top, (g, s) in enumerate(cells[d + 1])
        isempty(s) || (idx[d + 1][s] = Int32(g))
    end
    tab = [Vector{Vector{AbstractSimplex{Int32}}}() for _ in 0:top]
    for d in 1:top
        for s in cells[d + 1]
            fs = Vector{AbstractSimplex{Int32}}(undef, d + 1)
            for i in 0:d
                t = Int32[s[j] for j in 1:d + 1 if j != i + 1]
                fs[i + 1] = t in lset ? AbstractSimplex{Int32}(mask(d - 1), base_of[t[1]]) : AbstractSimplex{Int32}(0, idx[d][t])
            end
            push!(tab[d + 1], fs)
        end
    end
    X = table_simplicial_set([length(c) for c in cells], tab; name = name, info = ModelInfo(kind, cells, idx, lset, base_of, nb))
    return X
end

"""
    nondegenerate_counts(X, top = nothing) -> Vector{Int}

The numbers of nondegenerate simplices of the effective set `X` in dimensions `0..top`; `top` defaults to the top dimension recorded by
`quotient_model` or `finite_simplicial_set` (there can be empty dimensions below it: the contractible model of ``S^{2}`` has counts [1, 0, 1]).
"""
function nondegenerate_counts(X::SimplicialSet, top::Union{Nothing,Integer} = nothing)
    if top === nothing
        top = X.info isa ModelInfo ? length(X.info.cells) - 1 : (X.info isa AbstractVector ? length(X.info) - 1 :
              throw(ArgumentError("nondegenerate_counts: give the top dimension of $(X.name)")))
    end
    return Int[length(X.basis(n)) for n in 0:top]
end

"""
    input_model(facets, kind; name = "") -> SimplicialSet{Int32}

`kind` is `:raw` (the simplicial set of K, all its vertices), `:reduce` (a spanning forest collapsed: one vertex per component) or
`:contractible` (Sage's greedy contractible subcomplex of each component plus the spanning completion, collapsed).
"""
function input_model(facets::AbstractVector{Vector{Int32}}, kind::Symbol; name::AbstractString = "")
    kind in (:raw, :reduce, :contractible) || throw(ArgumentError("input_model: unknown kind $kind (raw, reduce, contractible)"))
    isempty(facets) && throw(ArgumentError("input_model: no facets"))
    kind === :raw && return quotient_model(facets, Subcomplex[]; kind = kind, name = name)
    edges = all_faces(facets)
    edges = length(edges) >= 2 ? edges[2] : Vector{Int32}[]
    Ls = Subcomplex[]
    for (cfacets, cverts) in components(facets)
        L = if kind === :reduce
            Subcomplex(Set{Int32}([cverts[1]]), Set{Vector{Int32}}([Int32[cverts[1]]]))
        else
            closure_of(contractible_greedy(cfacets))
        end
        push!(Ls, spanning_completion!(L, edges))
    end
    return quotient_model(facets, Ls; kind = kind, name = name)
end
input_model(facets::AbstractVector{<:AbstractVector{<:Integer}}, kind::Symbol; kw...) =
    input_model(Vector{Int32}[sort!(Int32.(f)) for f in facets], kind; kw...)

"""
    quotient_map(raw, model) -> SimplicialMorphism

The simplicial map from `input_model(K, :raw)` to a model of the same K: a simplex outside the collapsed subcomplex goes to its
generator, one inside goes to its base vertex fully degenerated.
"""
function quotient_map(raw::SimplicialSet{Int32}, model::SimplicialSet{Int32})
    ri = raw.info::ModelInfo; mi = model.info::ModelInfo
    ri.nbases == 0 || throw(ArgumentError("quotient_map: the source is not a raw model"))
    simplex_rule = function (m, g)
        s = ri.cells[m + 1][g]
        s in mi.lset && return AbstractSimplex{Int32}(mask(m), mi.base_of[s[1]])
        return AbstractSimplex{Int32}(0, mi.idx[m + 1][s])
    end
    return SimplicialMorphism{Int32,Int32}("quotient", raw, model, simplex_rule)
end
