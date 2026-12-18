# SPDX-License-Identifier: GPL-3.0-or-later
# Universal covers of finite simplicial complexes with finite fundamental group. Docstrings cite the method and a reference.
#
# The cover of a complex K whose edge-path group G = pi_1(K) is finite: the coset table of the trivial subgroup (Pi1.coset_enumeration, on the Tietze-simplified presentation of
# the gate) is lifted to the original generators (the non-tree edges of the spanning tree of Pi1.edge_path_presentations) through the stack of the Tietze moves; a simplex
# (v_0 < ... < v_k) at the coset c lifts to the simplex with the vertices (v_i, c . l(v_0, v_i)), where l(u, v) is the generator of the edge uv (empty for a tree edge).
# That the lifts are closed under faces is exactly that the triangle relators act trivially (Hatcher, Algebraic Topology, 1.3, "Representing covering spaces by permutations").

"""
    UniversalCover

The result of `universal_cover`.

`status` is one of
- `:trivial`: ``\\pi_{1}`` is trivial (the Tietze moves of the gate empty the presentation, or the enumeration has one coset and the gate on the complex agrees). The cover is the complex.
- `:finite`: ``\\pi_{1}`` has order `order`. `cover_facets` are the facets of the universal cover, on the vertices `(index of v in vertices - 1) * order + coset`.
- `:infinite`: the abelianization has free rank above 0, so ``\\pi_{1}`` is infinite (no enumeration is run).
- `:over_coset_limit`: the enumeration passed `coset_limit` live cosets, so ``\\pi_{1}`` is infinite or larger than the limit.
- `:over_budget`: the call passed `exec.seconds`, a deadline for the whole call. The presentation, the enumeration and the gate on the cover each stop at it, and `reason` says where.
- `:undecided`: the enumeration finished but the gate could not decide that the cover is simply connected. This cannot happen for a correct enumeration unless the gate has no certificate for it. The enumeration and the cover are returned.

For `:trivial` and `:finite` the proofs are checked:
- `table_certificate`: the table on the simplified relators;
- `lift_certificate`: the lifted permutations on the original triangle relators;
- `gate`: the ``\\pi_{1}`` gate on the cover, which is trivial;
- `deck_ok`: the deck transformations of the generators are automorphisms of the cover.
"""
struct UniversalCover
    status::Symbol
    order::Union{Nothing,Int}
    reason::String
    facets::Vector{Vector{Int}}
    vertices::Vector{Int}
    cover_facets::Vector{Vector{Int}}
    enumeration::Union{Nothing,Pi1.CosetEnumeration}
    table_certificate::Union{Nothing,Pi1.CosetCertificate}
    lift_certificate::Union{Nothing,Pi1.CosetCertificate}
    generator_perms::Vector{Vector{Int}}
    gate::Union{Nothing,Pi1.GateResult}
    abelianization::AbelianGroup
    deck_ok::Union{Nothing,Bool}
    moves_sha256::String
    coset_limit::Int
    seconds::Float64
end

"The numbers of simplices of each dimension of the complex spanned by `facets` (index d + 1 is dimension d)."
function face_counts(facets)
    seen = Set{Vector{Int}}()
    for f in facets
        n = length(f)
        for mask in 1:(1 << n) - 1
            push!(seen, Int[f[i] for i in 1:n if (mask >> (i - 1)) & 1 == 1])
        end
    end
    top = maximum(length, seen)
    counts = zeros(Int, top)
    for s in seen
        counts[length(s)] += 1
    end
    return counts
end

"The number of simplices (all dimensions, no empty simplex) of the complex spanned by `facets`."
simplex_count(facets) = sum(face_counts(facets))

# the table lifted to every generator of the original presentation: a permutation of the cosets for each, through the stack of Tietze moves (as Gate.jl does for a finite quotient)
function lift_generators(P0::Pi1.Presentation, e::Pi1.CosetEnumeration, stack)
    N = e.order
    full = [collect(1:N) for _ in 1:P0.ngens]
    for (col, x) in enumerate(e.gens)
        full[x] = Int.(e.table[:, col])
    end
    invs = [Pi1.perm_inv(f) for f in full]
    cur = zeros(Int, N)
    for (x, w) in Iterators.reverse(stack)
        full[x] = copy(Pi1.eval_perm!(cur, w, full, invs)); invs[x] = Pi1.perm_inv(full[x])
    end
    return full
end

# the facets of the cover: facet f at coset c has the vertices (v, c . l(v_0, v)), numbered (rank(v) - 1) * N + coset
function lift_facets(facets, vertices, gens, perms, N::Int)
    vidx = Dict(v => i for (i, v) in enumerate(vertices))
    genid = Dict(g => k for (k, g) in enumerate(gens))
    out = Vector{Vector{Int}}()
    sizehint!(out, length(facets) * N)
    for f in facets, c in 1:N
        v0 = f[1]
        push!(out, Int[(vidx[v] - 1) * N + (v == v0 || !haskey(genid, (v0, v)) ? c : perms[genid[(v0, v)]][c]) for v in f])
    end
    return out
end

"The sorted facets of a complex given as a list of vertex lists or as a facet `Space` (a space built by a construction has none and is an `ArgumentError`)."
cover_input(facets::AbstractVector{<:AbstractVector{<:Integer}}) = [sort!(unique(Int.(f))) for f in facets]
function cover_input(S::Space)
    S.facets === nothing && throw(ArgumentError("universal_cover: $(S.name) is not given by facets; universal covers are taken for spaces given by facets (`facet_space`)"))
    return cover_input(S.facets)
end
cover_input(x) = throw(ArgumentError("universal_cover: expected a list of facets or a Space given by facets, not a $(typeof(x))"))

"""
    universal_cover(facets; exec = nothing, coset_limit = nothing) -> UniversalCover
    universal_cover(S::Space; kw...)

The universal cover of the connected complex with the given maximal faces (or of a `Space` given by facets), when its fundamental group is finite. A disconnected complex is an `ArgumentError`: take one component.

The cover is built in five steps.
1. The edge-path presentation of the complex (`Pi1.edge_path_presentations`) is simplified by the Tietze moves of the gate (`Pi1.simplified_component`). If nothing is left, the group is trivial and the cover is the complex. If the abelianization has free rank above 0, the group is infinite (`status = :infinite`).
2. Otherwise `Pi1.coset_enumeration` enumerates the cosets of the trivial subgroup on the simplified presentation, up to `coset_limit` live cosets (default `exec.coset_limit`, ``2^{20}``). Past the limit the status is `:over_coset_limit` and the limit is reported. The table is lifted to the original generators through the Tietze moves.
3. `Pi1.check_coset_table`, which shares no code with the enumerator, checks that the table is closed, that the simplified relators act trivially, and that it is transitive and regular. The lifted permutations are checked against the original triangle relators, which shows that the lift of the simplices is well defined.
4. The facets are lifted to the cover on the vertices ``V \\times G``. The cover is connected, and the ``\\pi_{1}`` gate (`Pi1.pi1_gate`) must report it trivial. That proves that the enumerated group is the whole of ``\\pi_{1}``: the cover that belongs to the kernel of ``\\pi_{1} \\to G`` has the trivial group, so ``|\\pi_{1}| = |G|``. A gate that reports the cover nontrivial signals an inconsistency (an error); one that cannot decide gives `:undecided`.
5. The deck transformations of the generators of the table, taking the vertex ``(v, c)`` to ``(v, c \\cdot d)``, are checked to be automorphisms of the cover.

**Method.** Universal covering space of a simplicial complex from the permutation representation on the cosets of the trivial subgroup of its edge-path group.

**Reference.** Hatcher, Algebraic Topology, 1.3 (covering spaces and permutations), and Spanier, Algebraic Topology, 3.6 (edge-path group) and 2.5 (coverings), with Todd-Coxeter enumeration (Holt-Eick-O'Brien, Handbook of Computational Group Theory, 5.1).
"""
function universal_cover(facets; exec::Union{Nothing,ExecutionConfig} = nothing, coset_limit::Union{Nothing,Integer} = nothing)
    t0 = time()
    exec = exec === nothing ? default_execution() : exec
    limit = coset_limit === nothing ? exec.coset_limit : Int(coset_limit)
    fs = cover_input(facets)
    isempty(fs) && throw(ArgumentError("universal_cover: no facets"))
    deadline = t0 + Float64(exec.seconds)          # the whole call, including the gate on the cover, is bounded by exec.seconds (the gate on a cover of 4 x 10^5 facets is long)
    out_of_time(where) = "exec.seconds = $(exec.seconds) passed in $where"
    comps = try Pi1.edge_path_presentations(fs; deadline) catch e; e isa Pi1.DeadlineExceeded || rethrow()
        return UniversalCover(:over_budget, nothing, out_of_time(e.where), fs, Int[], Vector{Int}[], nothing, nothing, nothing, Vector{Int}[], nothing, AbelianGroup(0, Int[]), nothing, "", limit, time() - t0) end
    length(comps) == 1 || throw(ArgumentError("universal_cover: the complex has $(length(comps)) connected components; take the cover of one component"))
    c = comps[1]
    comp = try Pi1.simplified_component(c; deadline) catch e; e isa Pi1.DeadlineExceeded || rethrow()
        return UniversalCover(:over_budget, nothing, out_of_time(e.where), fs, c.vertices, Vector{Int}[], nothing, nothing, nothing, Vector{Int}[], nothing, AbelianGroup(0, Int[]), nothing, "", limit, time() - t0) end
    (; P0, P, moves, stack, simp, ab) = comp
    msha = Pi1.moves_sha256(moves)
    stopped(status, reason; e = nothing) = UniversalCover(status, nothing, reason, fs, c.vertices, Vector{Int}[], e, nothing, nothing, Vector{Int}[], nothing, ab, nothing, msha, limit, time() - t0)
    if simp.gens == 0
        N = 1
        perms = [[1] for _ in 1:P0.ngens]
        lift = Pi1.check_coset_table(ones(Int32, 1, P0.ngens), P0.relators)
        lift.ok || error("universal_cover: the trivial table does not satisfy the original relators: $(lift.failure)")
        g = Pi1.pi1_gate(fs)
        g.outcome === :trivial || error("universal_cover: the Tietze moves empty the presentation but the gate says $(g.outcome)")
        return UniversalCover(:trivial, 1, "the Tietze moves of the gate leave no generator", fs, c.vertices, fs, nothing, nothing, lift, perms, g, ab, true, msha, limit, time() - t0)
    end
    ab.free_rank > 0 && return stopped(:infinite, "the abelianization $(ab) has free rank $(ab.free_rank), so pi_1 is infinite")
    e = Pi1.coset_enumeration(P; limit, seconds = max(deadline - time(), 0.001))
    e.status === :over_limit && return stopped(:over_coset_limit, "the Todd-Coxeter enumeration passed coset_limit = $limit live cosets (pi_1 is infinite or larger than the limit)"; e)
    e.status === :over_budget && return stopped(:over_budget, "the Todd-Coxeter enumeration ran out of time (exec.seconds = $(exec.seconds))"; e)
    N = e.order
    tcert = Pi1.check_coset_table(e.table, e.relators)
    tcert.ok || error("universal_cover: the coset table failed its own check: $(tcert.failure)")
    perms = lift_generators(P0, e, stack)
    lcert = Pi1.check_coset_table(reduce(hcat, [Int32.(p) for p in perms]; init = Matrix{Int32}(undef, N, 0)), P0.relators; regular_max = 0)
    lcert.ok || error("universal_cover: the lifted permutations do not satisfy the original relators: $(lcert.failure)")
    cover = lift_facets(fs, c.vertices, c.gens, perms, N)
    g = try Pi1.pi1_gate(cover; deadline) catch err; err isa Pi1.DeadlineExceeded || rethrow()
        return stopped(:over_budget, "the gate on the cover ($N times the simplices: $(N * simplex_count(fs))) was not finished: " * out_of_time(err.where); e) end
    length(g.components) == 1 || error("universal_cover: the cover has $(length(g.components)) components, but the table is transitive")
    status = N == 1 ? :trivial : :finite
    reason = ""
    if g.outcome === :nontrivial
        error("universal_cover: the gate says the cover is not simply connected, but the enumeration of the trivial subgroup gave order $N (a disagreement between two routes)")
    elseif g.outcome !== :trivial
        status = :undecided
        reason = "the cover has $N times the vertices and the gate could not decide that it is simply connected (outcome $(g.outcome))"
    end
    deck_ok = deck_generators_ok(e.table, cover, N, length(c.vertices))
    return UniversalCover(status, status === :undecided ? nothing : N, reason, fs, c.vertices, cover, e, tcert, lcert, perms, g, ab, deck_ok, msha, limit, time() - t0)
end
universal_cover(S::Space; kw...) = universal_cover(cover_input(S); kw...)

# the deck transformation of the coset d, on the vertices of the cover: (v, c) -> (v, phi(c)); checked for the generators of the table (they generate the others)
function deck_vertex_map(phi::AbstractVector{<:Integer}, N::Int, nverts::Int)
    out = Vector{Int}(undef, nverts * N)
    for r in 1:nverts, c in 1:N
        out[(r - 1) * N + c] = (r - 1) * N + phi[c]
    end
    return out
end

function deck_generators_ok(table::AbstractMatrix{<:Integer}, cover::Vector{Vector{Int}}, N::Int, nverts::Int)
    N == 1 && return true
    set = Set(cover)
    for x in 1:size(table, 2)
        phi = Pi1.deck_map(table, table[1, x])
        phi === nothing && return false
        vm = deck_vertex_map(phi, N, nverts)
        all(f -> Int[vm[v] for v in f] in set, cover) || return false
    end
    return true
end

"""
    deck_transformations(U::UniversalCover) -> Vector{Vector{Int}}

The N deck transformations of a `:finite` or `:trivial` cover, each as a permutation of the cover's vertex numbers `(rank - 1) * N + coset`, in the order of the cosets (the first is the identity).

**Method.** The centralizer of the regular permutation representation (`Pi1.deck_map`).

**Reference.** Hatcher, Algebraic Topology, 1.3 (the group of deck transformations of a normal cover).
"""
function deck_transformations(U::UniversalCover)
    U.status in (:finite, :trivial) || throw(ArgumentError("deck_transformations: the cover has status $(U.status)"))
    N = U.order
    nverts = length(U.vertices)
    N == 1 && return [collect(1:nverts)]
    table = U.enumeration.table
    return [deck_vertex_map(Pi1.deck_map(table, d), N, nverts) for d in 1:N]
end

# ---- canonical and readable forms ---------------------------------------------------------------------------------------------------------------------------------
coset_certificate_dict(c::Nothing) = nothing
coset_certificate_dict(c::Pi1.CosetCertificate) = Dict{String,Any}("ok" => c.ok, "order" => c.order, "generators" => c.generators, "closed" => c.closed, "relators" => c.relators,
                                                     "transitive" => c.transitive, "regular" => c.regular, "failure" => c.failure)

"""
    to_dict(U::UniversalCover; run = false) -> Dict{String,Any}

The canonical form (schema `teocalli-universal-cover/1`): status, order, reason, the numbers of simplices of the complex and of its cover, the hashes of the Tietze moves and of the
coset table, the two certificates, the gate's outcome on the cover, the check of the deck transformations, and the abelianization. `run = true` adds the seconds and the
enumeration's peak and counters.
"""
function to_dict(U::UniversalCover; run::Bool = false)
    base = face_counts(U.facets)
    d = Dict{String,Any}("schema" => "teocalli-universal-cover/1", "status" => String(U.status), "order" => U.order, "reason" => U.reason, "base_simplices" => base,
                         "cover_simplices" => U.order === nothing ? nothing : U.order .* base, "vertices" => length(U.vertices), "abelianization" => group_dict(U.abelianization),
                         "moves_sha256" => U.moves_sha256, "table_sha256" => U.enumeration === nothing || U.enumeration.status !== :complete ? nothing :
                             bytes2hex(sha256(join(U.enumeration.table, ","))),
                         "table_certificate" => coset_certificate_dict(U.table_certificate), "lift_certificate" => coset_certificate_dict(U.lift_certificate),
                         "gate_on_cover" => U.gate === nothing ? nothing : String(U.gate.outcome), "deck_ok" => U.deck_ok, "coset_limit" => U.coset_limit)
    if run
        d["seconds"] = U.seconds
        U.enumeration === nothing || (d["enumeration"] = Dict{String,Any}("status" => String(U.enumeration.status), "peak" => U.enumeration.peak, "defined" => U.enumeration.defined,
                                                                              "lookaheads" => U.enumeration.lookaheads, "compactions" => U.enumeration.compactions))
    end
    return d
end

function Base.show(io::IO, ::MIME"text/plain", U::UniversalCover)
    println(io, "universal cover: ", U.status === :trivial ? "pi_1 is trivial (the complex is its own cover)" :
                U.status === :finite ? "pi_1 has order $(U.order); the cover has $(U.order) times the simplices" : String(U.status))
    isempty(U.reason) || println(io, "  ", U.reason)
    U.status in (:trivial, :finite) && print(io, "  certificates: table ", U.table_certificate === nothing ? "-" : U.table_certificate.ok ? "ok" : "FAILED", ", lift ", U.lift_certificate.ok ? "ok" : "FAILED",
                                         ", gate on the cover ", U.gate.outcome, ", deck transformations ", U.deck_ok ? "ok" : "FAILED")
end
Base.show(io::IO, U::UniversalCover) = print(io, "UniversalCover(:", U.status, U.order === nothing ? "" : ", order $(U.order)", ")")
