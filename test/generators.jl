# SPDX-License-Identifier: GPL-3.0-or-later
# Supposition generators for the property tests, shared by properties.jl, properties_spaces.jl, properties_tower.jl and batch/properties.jl. Included once (each includer guards with
# `isdefined(Main, :GENERATORS_LOADED) || include(...)`).
#
# Two kinds:
#  - the shapes of the algebra layer (random complexes with known homology, random filtered complexes): the parameters of the seeded generators of algebra/helpers.jl;
#  - spaces: finite simplicial complexes (vertex-id lists, built from drawn vectors so that Supposition shrinks them to fewer facets, fewer vertices, lower ids), simply
#    connected ones for the Whitehead tower, finite simplicial sets that are not complexes (quotients, products, wedges, smash products), subcomplex pairs A ⊂ X,
#    simplicial maps, relabellings and one barycentric subdivision.
# The helper functions here (faces, connectedness, Euler characteristic, relabelling, subdivision) are written independently of src/ on purpose: they are the reference
# the properties compare against.
using Random
using Supposition, Supposition.Data
using Teocalli
using Teocalli: delta, sphere, moore, simplicial_set, wedge, smash_product, quotient_model, closure_of, Subcomplex

const GENERATORS_LOADED = true
const SEEDS = Data.Integers{UInt32}()

# ---- algebra layer ----------------------------------------------------------------------------------------------------------------------------------------

# The shape of a random complex with a known homology (the arguments of `random_complex_data`): degrees 0..top, ranks, diagonal entries, the basis change.
const COMPLEX_SHAPE = @composed function complex_shape(top = Data.Integers(1, 3),
                                 xs = Data.Vectors(Data.Integers(0, 3); min_size = 4, max_size = 4),
                                 ys = Data.Vectors(Data.Integers(0, 3); min_size = 4, max_size = 4),
                                 ranks = Data.Vectors(Data.Integers(0, 3); min_size = 3, max_size = 3),
                                 entries = Data.Vectors(Data.SampledFrom([1, 2, 3, 4, 6]); min_size = 9, max_size = 9),
                                 nops = Data.Integers(0, 30), maxop = Data.Integers(1, 3), seed = SEEDS)
    xs = xs[1:top + 1]; ys = ys[1:top + 1]
    diags = Vector{Int}[]; k = 0
    for n in 1:top
        m = min(ranks[n], xs[n + 1], ys[n])
        push!(diags, entries[k + 1:k + m]); k += m
    end
    (; top, xs, ys, diags, nops, maxop, seed)
end

# The parameters of a random filtered complex and a filtration-lowering perturbation (`random_leveled_complex`, `random_lowering_perturbation`).
const LEVELED_SHAPE = @composed function leveled_shape(seed = SEEDS, nlev = Data.Integers(2, 4), top = Data.Integers(1, 3), density = Data.Integers(1, 6))
    (; seed, nlev, top, density = density / 10)
end

# small simplicial sets with their top dimensions, for products
const SMALL_SETS = [("Delta^1", () -> delta(1), 1), ("Delta^2", () -> delta(2), 2), ("S^1", () -> sphere(1), 1), ("S^2", () -> sphere(2), 2),
                    ("S^3", () -> sphere(3), 3), ("M(Z/2,1)", () -> moore(2, 1), 2), ("M(Z/2,2)", () -> moore(2, 2), 3), ("M(Z/3,3)", () -> moore(3, 3), 4)]
# Two small simplicial sets (indices into `SMALL_SETS`) whose product has dimension at most 5.
const SMALL_PAIR = @composed function small_pair(i = Data.Integers(1, length(SMALL_SETS)), j = Data.Integers(1, length(SMALL_SETS)))
    assume!(SMALL_SETS[i][3] + SMALL_SETS[j][3] <= 5)
    (SMALL_SETS[i][1], SMALL_SETS[j][1])
end
set_named(name) = SMALL_SETS[findfirst(s -> s[1] == name, SMALL_SETS)]

# ---- reference functions on facet lists ----------------------------------------------------------------------------------------------------------------------

const Facets = Vector{Vector{Int}}

"The maximal faces of the given sets (each sorted and without repeats), in lexicographic order."
function maximal_sets(fs)
    sets = unique!([sort!(unique(f)) for f in fs if !isempty(f)])
    keep = [s for s in sets if !any(t -> t != s && issubset(s, t), sets)]
    return Facets(sort!(keep))
end

"All faces of the complex: `faces_by_dim(fs)[d + 1]` are its d-simplices, sorted."
function faces_by_dim(fs)
    top = maximum(length, fs) - 1
    out = [Set{Vector{Int}}() for _ in 0:top]
    for f in fs, mask in 1:(1 << length(f)) - 1
        s = sort!(Int[f[i] for i in 1:length(f) if (mask >> (i - 1)) & 1 == 1])   # sorted, so that a face shared by unsorted facets is counted once
        push!(out[length(s)], s)
    end
    return [sort!(collect(S)) for S in out]
end

vertices_of(fs) = sort!(unique!(reduce(vcat, fs)))
euler_char(fs) = sum((-1)^(d - 1) * length(F) for (d, F) in enumerate(faces_by_dim(fs)))

"The number of connected components (union-find on the vertices)."
function ncomponents(fs)
    vs = vertices_of(fs); idx = Dict(v => i for (i, v) in enumerate(vs))
    parent = collect(1:length(vs))
    find(x) = (while parent[x] != x; parent[x] = parent[parent[x]]; x = parent[x]; end; x)
    for f in fs, v in f[2:end]
        parent[find(idx[v])] = find(idx[f[1]])
    end
    return length(unique(find(i) for i in eachindex(vs)))
end

"The suspension of a facet list: two new apexes joined to every facet (vertex ids above the largest)."
function facet_suspension(fs)
    a = maximum(maximum, fs) + 1
    return maximal_sets(vcat([vcat(f, a) for f in fs], [vcat(f, a + 1) for f in fs]))
end

"A random relabelling: injective into 0..3v - 1, facets and the vertices in them in random order (the seed fixes everything)."
function relabel(fs, seed::Integer)
    rng = Xoshiro(seed)
    vs = vertices_of(fs)
    new = randperm(rng, 3 * length(vs))[1:length(vs)] .- 1
    m = Dict(zip(vs, new))
    return shuffle!(rng, [shuffle!(rng, [m[v] for v in f]) for f in fs])
end

"""
One barycentric subdivision: the vertices are the faces of the complex, the facets the maximal chains of faces (one per facet F and ordering of F). Vertex ids are the
indices of the faces in `faces_by_dim` order.
"""
function barycentric(fs)
    fb = faces_by_dim(fs)
    id = Dict{Vector{Int},Int}(); k = 0
    for F in fb, s in F
        id[s] = (k += 1)
    end
    out = Vector{Vector{Int}}()
    for f in fs
        permute(vs) = length(vs) <= 1 ? [vs] : [vcat(v, p) for v in vs for p in permute(setdiff(vs, [v]))]
        for p in permute(f)
            push!(out, [id[sort(p[1:i])] for i in 1:length(p)])
        end
    end
    return maximal_sets(out)
end

# ---- generators of simplicial complexes ----------------------------------------------------------------------------------------------------------------------

"A finite simplicial complex: up to 6 sets of up to 4 vertices among 0..6, reduced to its maximal faces (dimension at most 3)."
const FACETS = @composed function facets_gen(fs = Data.Vectors(Data.Vectors(Data.Integers(0, 6); min_size = 1, max_size = 4); min_size = 1, max_size = 6))
    maximal_sets(fs)
end

"A smaller complex (at most 3 sets of at most 4 vertices among 0..5), for the properties that subdivide it."
const SMALL_FACETS = @composed function small_facets_gen(fs = Data.Vectors(Data.Vectors(Data.Integers(0, 5); min_size = 1, max_size = 4); min_size = 1, max_size = 3))
    maximal_sets(fs)
end

const NAMED_SC = [
    [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],                                                                   # S^2
    [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4]],                                          # S^3
    [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [0, 4, 5], [0, 4, 6], [0, 5, 6], [4, 5, 6]],                          # S^2 v S^2
]

"""
A simply connected complex of dimension at most 3: a named sphere or wedge of spheres, or the suspension of a connected complex (a cycle of 3..5 vertices with up to
two more sets, each through a vertex of the cycle: connected by construction, of dimension at most 2). Shrinks to S^2.
"""
const SC_FACETS = @composed function sc_facets(pick = Data.Integers(0, 3), c = Data.Integers(3, 5),
                          extra = Data.Vectors(Data.Vectors(Data.Integers(0, 6); min_size = 0, max_size = 2); min_size = 0, max_size = 2),
                          anchors = Data.Vectors(Data.Integers(0, 4); min_size = 2, max_size = 2))
    pick == 0 && return NAMED_SC[1]
    pick == 2 && return NAMED_SC[2]
    pick == 3 && return NAMED_SC[3]
    cyc = [[i, mod(i + 1, c)] for i in 0:c - 1]
    ext = [vcat(anchors[k] % c, extra[k]) for k in eachindex(extra)]
    return facet_suspension(maximal_sets(vcat(cyc, ext)))
end

# ---- relabellings, subdivisions -----------------------------------------------------------------------------------------------------------------------------

"A seed for `relabel`."
const RELABEL = SEEDS

# ---- pairs A ⊂ X ---------------------------------------------------------------------------------------------------------------------------------------------

"""
A complex X with a connected subcomplex A, the closure of one or two faces of X (the faces are drawn as a facet index and a vertex mask). Connected, because the quotient
X/A collapses A to one point.
"""
const PAIR = @composed function pair_gen(X = FACETS, picks = Data.Vectors(Data.Pairs(Data.Integers(1, 6), Data.Integers(1, 15)); min_size = 1, max_size = 2))
    subs = Vector{Int}[]
    for (i, m) in picks
        f = X[(i - 1) % length(X) + 1]
        s = [f[j] for j in eachindex(f) if (m >> (j - 1)) & 1 == 1]
        push!(subs, isempty(s) ? [f[1]] : s)
    end
    A = maximal_sets(subs)
    assume!(ncomponents(A) == 1)
    (; X, A)
end

"""
Two subcomplexes X and Y of a complex K (each the closure of a nonempty set of facets of K, together all of K) meeting in A = X ∩ Y, which must be nonempty.
Returns `(K, X, Y, A)` as facet lists.
"""
const GLUING = @composed function gluing_gen(K = FACETS, maskx = Data.Integers(1, 63), masky = Data.Integers(1, 63))
    n = length(K)
    ix = [i for i in 1:n if (maskx >> (i - 1)) & 1 == 1]; iy = [i for i in 1:n if (masky >> (i - 1)) & 1 == 1]
    isempty(ix) && (ix = [1]); isempty(iy) && (iy = [n])
    iy = union(iy, setdiff(1:n, ix))                                  # together all of K
    X = K[ix]; Y = K[iy]
    fx = Set(reduce(vcat, faces_by_dim(X))); fy = Set(reduce(vcat, faces_by_dim(Y)))
    common = collect(intersect(fx, fy))
    assume!(!isempty(common))
    (; K, X, Y, A = maximal_sets(common))
end

# ---- simplicial maps -----------------------------------------------------------------------------------------------------------------------------------------

"""
A simplicial map of complexes K -> L from a monotone vertex map (the vertices of K in increasing order go to nondecreasing vertices of L): L is the complex generated by the
images of the facets of K and some extra sets. Returns `(K, L, phi)` with `phi` a Dict of vertices.
"""
const SMAP = @composed function smap_gen(K = FACETS, steps = Data.Vectors(Data.Integers(0, 1); min_size = 7, max_size = 7),
                       extra = Data.Vectors(Data.Vectors(Data.Integers(0, 4); min_size = 1, max_size = 3); min_size = 0, max_size = 2))
    vs = vertices_of(K)
    images = cumsum(steps[1:length(vs)])
    phi = Dict(zip(vs, images))
    L = maximal_sets(vcat([[phi[v] for v in f] for f in K], extra))
    (; K, L, phi)
end
