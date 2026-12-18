# SPDX-License-Identifier: GPL-3.0-or-later
# Small finite permutation groups and the search for nontrivial homomorphisms into them.
# Product convention: (a * b)[p] = b[a[p]] ("apply a, then b"), so a word x1 x2 ... evaluates left to right.
# There are no multiplication tables: elements are permutation vectors (A_7 has 2520 of them, a table would have 6.3 million entries).

"""
    perm_mul(a, b)

Product of two permutations: apply `a`, then `b`.
"""
perm_mul(a::AbstractVector{<:Integer}, b::AbstractVector{<:Integer}) = [b[a[p]] for p in eachindex(a)]

"The inverse permutation."
function perm_inv(a::AbstractVector{<:Integer})
    r = Vector{Int}(undef, length(a))
    for (p, q) in enumerate(a)
        r[q] = p
    end
    return r
end

"""
    eval_perm!(cur, w, perms, invs) -> cur

Overwrite `cur` with the product of the permutations of the letters of the word `w` (`perms[g]` for g > 0, `invs[-g]` for g < 0),
read left to right.
"""
function eval_perm!(cur::Vector{Int}, w::AbstractVector{<:Integer}, perms, invs)
    for p in eachindex(cur)
        cur[p] = p
    end
    for g in w
        h = g > 0 ? perms[g] : invs[-g]
        for p in eachindex(cur)
            cur[p] = h[cur[p]]
        end
    end
    return cur
end

is_identity_perm(a::AbstractVector{<:Integer}) = all(p -> a[p] == p, eachindex(a))

"""
    FiniteGroup

A permutation group: its elements (permutation vectors, the identity first), their inverses, and one representative of each
conjugacy class (found as orbits of conjugation by the generators; the class of the identity is last). Built by closure.

**Method.** Orbit enumeration of the generated group.

**Reference.** Holt-Eick-O'Brien, Handbook of CGT, 3.1.
"""
struct FiniteGroup
    name::String
    degree::Int
    elements::Vector{Vector{Int}}
    inverses::Vector{Vector{Int}}
    identity::Int
    class_reps::Vector{Int}
end

Base.length(G::FiniteGroup) = length(G.elements)

function FiniteGroup(name::AbstractString, gens::Vector{Vector{Int}})
    n = length(gens[1])
    id = collect(1:n)
    elements = [id]; index = Dict(id => 1)
    head = 1
    while head <= length(elements)
        a = elements[head]; head += 1
        for g in gens
            b = perm_mul(a, g)
            haskey(index, b) || (push!(elements, b); index[b] = length(elements))
        end
    end
    N = length(elements)
    ginv = [perm_inv(g) for g in gens]
    cls = zeros(Int, N); reps = Int[]
    for a in 1:N
        cls[a] == 0 || continue
        push!(reps, a); cls[a] = length(reps)
        queue = [a]; head = 1
        while head <= length(queue)
            b = elements[queue[head]]; head += 1
            for (g, gi) in zip(gens, ginv)
                c = index[perm_mul(perm_mul(gi, b), g)]
                cls[c] == 0 && (cls[c] = length(reps); push!(queue, c))
            end
        end
    end
    reps = vcat(filter(!=(1), reps), [1])             # the trivial class last: nontrivial candidates come first
    return FiniteGroup(String(name), n, elements, [perm_inv(a) for a in elements], 1, reps)
end

"""
    A5() / SL25() / PSL27() / A7()

``A_{5}`` on 5 points (order 60); SL(2,5) on the 24 nonzero vectors of ``F_{5}^{2}`` (order 120); PSL(2,7) on the 8 points of the projective
line over ``F_{7}`` (order 168); ``A_{7}`` on 7 points (order 2520).

**Method.** Permutation representations.

**Reference.** Huppert, Endliche Gruppen I, II.6 (SL(2,q), PSL(2,q)).
"""
A5() = FiniteGroup("A5", [[2, 3, 4, 5, 1], [2, 3, 1, 4, 5]])
A7() = FiniteGroup("A7", [[2, 3, 4, 5, 6, 7, 1], [2, 3, 1, 4, 5, 6, 7]])

function SL25()
    vecs = [(a, b) for a in 0:4 for b in 0:4 if (a, b) != (0, 0)]
    idx = Dict(v => i for (i, v) in enumerate(vecs))
    act(m) = [idx[((m[1] * a + m[2] * b) % 5, (m[3] * a + m[4] * b) % 5)] for (a, b) in vecs]
    return FiniteGroup("SL25", [act((1, 1, 0, 1)), act((1, 0, 1, 1))])
end

function PSL27()
    # points 1..7 are 0..6, point 8 is infinity; t: x -> x + 1, s: x -> -1/x
    t = [mod(x + 1, 7) + 1 for x in 0:6]; push!(t, 8)
    s = [x == 0 ? 8 : mod(-invmod(x, 7), 7) + 1 for x in 0:6]; push!(s, 1)
    return FiniteGroup("PSL27", [t, s])
end

const GROUP_BUILDERS = Dict("A5" => A5, "SL25" => SL25, "PSL27" => PSL27, "A7" => A7)
"The groups the gate tries, in this order. A_7 is the smallest of them that receives the triangle groups of (2,5,7), (3,5,7), (4,5,7)."
const GATE_GROUPS = ["A5", "SL25", "PSL27", "A7"]
"Build a gate group by name (no global cache: the largest takes a fraction of a second)."
group_by_name(name::AbstractString) = GROUP_BUILDERS[String(name)]()

"Value of a word under a map from generators to element indices of `G`, into the buffer `cur`."
eval_in_group!(cur::Vector{Int}, G::FiniteGroup, w, img) =
    eval_perm!(cur, w, _ElementView(G.elements, img), _ElementView(G.inverses, img))

# perms[g] = G.elements[img[g]] without building the list
struct _ElementView{V}
    list::V
    img::Vector{Int}
end
Base.getindex(v::_ElementView, g::Integer) = v.list[v.img[g]]

"""
    Budget(nodes, seconds)

Limits of one homomorphism search: backtracking nodes and wall-clock seconds.
"""
Base.@kwdef struct Budget
    nodes::Int = 2_000_000
    seconds::Float64 = 20.0
end

"""
    find_nontrivial_hom(P, G; budget = Budget()) -> (status, images)

Backtracking search for a homomorphism from the presentation `P` (alive generators only) to `G` that is not trivial. `status` is
`:found` with `images` a Dict generator → element index of `G`, `:none` if the search ended without one, or `:budget` if it ran out of
nodes or time. Generators are assigned greedily in the order that completes relators soonest; each relator is checked as soon as
all its generators are assigned; the first generator ranges over conjugacy-class representatives of `G` only (the class of the
identity last). The image need not be all of `G`: a nontrivial image proves the group of `P` nontrivial.

**Method.** Homomorphism search by backtracking.

**Reference.** Holt-Eick-O'Brien, Handbook of CGT, 9.1.
"""
function find_nontrivial_hom(P::Presentation, G::FiniteGroup; budget::Budget = Budget())
    gens = [x for x in 1:P.ngens if P.alive[x]]
    isempty(gens) && return (:none, Dict{Int,Int}())
    # assignment order: next generator completes the most relators, then occurs most with the assigned ones, then least id
    rels = [Set(abs(g) for g in r) for r in P.relators]
    order = Int[]; left = Set(gens); assigned = Set{Int}()
    while !isempty(left)
        best = nothing; bestkey = (0, 0, 0)
        for x in sort!(collect(left))
            done = count(r -> x in r && issubset(r, union(assigned, (x,))), rels)
            touch = count(r -> x in r && !isdisjoint(r, assigned), rels)
            key = (done, touch, 0)
            (best === nothing || key > bestkey) && (best = x; bestkey = key)
        end
        push!(order, best); delete!(left, best); push!(assigned, best)
    end
    pos = Dict(x => k for (k, x) in enumerate(order))
    bucket = [Word[] for _ in order]
    for r in P.relators
        push!(bucket[maximum(pos[abs(g)] for g in r)], r)
    end
    img = zeros(Int, P.ngens)
    cur = zeros(Int, G.degree)
    nodes = 0; t0 = time(); status = :none; result = Dict{Int,Int}()
    function rec(k)
        if k > length(order)
            if any(x -> img[x] != G.identity, order)
                result = Dict(x => img[x] for x in order); return true
            end
            return false
        end
        x = order[k]
        for a in (k == 1 ? G.class_reps : 1:length(G))
            nodes += 1
            if nodes > budget.nodes || (nodes & 0x3ff == 0 && time() - t0 > budget.seconds)
                status = :budget; return true
            end
            img[x] = a
            all(r -> is_identity_perm(eval_in_group!(cur, G, r, img)), bucket[k]) || continue
            rec(k + 1) && return true
        end
        img[x] = 0
        return false
    end
    found = rec(1)
    found && status == :none && return (:found, result)
    return (status, Dict{Int,Int}())
end
