# SPDX-License-Identifier: GPL-3.0-or-later
# The pi_1 gate: trivial / nontrivial / unknown, each with a certificate that is checked again by `verify_certificate`.
# Certificates hold generator numbers, move numbers and permutations only: never vertex labels or facets.
#
# Two kinds of positive certificate:
#   "tietze": the group is trivial; the list of elimination moves (x, i) that reaches the empty presentation.
#   "perm":   the group is not trivial; an image in S_n for every original generator such that every original relator evaluates
#             to the identity and some image is not the identity. One kind covers a character to Z/p (images are rotations of
#             p points), A_5, SL(2,5), PSL(2,7) and A_7, so that the check never looks at a group table.

using JSON

const CERT_SCHEMA = "teocalli-pi1/1"

"""
    ComponentResult

Outcome for one connected component. `kind` is `"tietze"` (trivial; `moves`), `"perm"` (nontrivial; `method` and `images`, one
permutation of 1..degree per original generator) or `"none"` (unknown). `presentation_sha` is the hash of the original
presentation the certificate refers to.
"""
struct ComponentResult
    index::Int
    nverts::Int
    original::NamedTuple{(:gens, :relators, :length),Tuple{Int,Int,Int}}
    simplified::NamedTuple{(:gens, :relators, :length),Tuple{Int,Int,Int}}
    outcome::Symbol
    kind::String
    moves::Vector{Tuple{Int,Int}}
    abelianization::AbelianGroup
    method::String                # kind "perm": "character Z/p", "A5", "SL25", "PSL27" or "A7"
    images::Vector{Vector{Int}}
    searched::Vector{String}      # groups whose search ended with :none or :budget, as "A5:none"
    presentation_sha::String
    seconds::Float64
end

"""
    GateResult

The entry's outcome (`:trivial` if every component is, `:nontrivial` if some component is, else `:unknown`) with the per-
component results.
"""
struct GateResult
    outcome::Symbol
    components::Vector{ComponentResult}
end

"Hash of a move list: SHA-256 of the text `x:i;x:i;…` under a version line."
moves_text(moves) = "teocalli-pi1-moves/1\n" * join(("$x:$i;" for (x, i) in moves))
moves_sha256(moves) = bytes2hex(sha256(moves_text(moves)))

"""
    presentation_sha256(P) -> String

SHA-256 of the generator count and the relators, in order. A certificate stores it, so a replay can tell that the presentation it
rebuilt from the facets is the one the certificate was made for (same spanning tree, same generator numbers, same relator order).
"""
presentation_sha256(P::Presentation) =
    bytes2hex(sha256("teocalli-presentation/1\n$(P.ngens)\n" * join((join(r, ",") for r in P.relators), ";")))

# ---- characters to Z/p ---------------------------------------------------------------------------------------------------

# nonzero v over F_p with R v = 0 (R given row by row), or nothing; Gaussian elimination mod p
function nullvector_mod(R::Matrix{Int}, p::Int)
    m, n = size(R)
    A = mod.(R, p)
    pivcol = Int[]; row = 1
    for col in 1:n
        row > m && break
        pr = findfirst(i -> A[i, col] != 0, row:m)
        pr === nothing && continue
        i = row + pr - 1
        A[row, :], A[i, :] = A[i, :], A[row, :]
        A[row, :] = mod.(A[row, :] .* invmod(A[row, col], p), p)
        for k in 1:m
            k != row && A[k, col] != 0 && (A[k, :] = mod.(A[k, :] .- A[k, col] .* A[row, :], p))
        end
        push!(pivcol, col); row += 1
    end
    free = setdiff(1:n, pivcol)
    isempty(free) && return nothing
    f = first(free)
    v = zeros(Int, n); v[f] = 1
    for (r, col) in enumerate(pivcol)
        v[col] = mod(-A[r, f], p)
    end
    return v
end

"""
    abelian_character(P0, P, stack, ab) -> (p, residues)

A nonzero homomorphism from the group of `P0` to ``\\mathbb{Z}/p``, as its residue on every original generator. `P` is `P0` after the Tietze moves
whose `stack` is given and `ab` the (nonzero) abelianization of `P`. p is the smallest prime factor of the first invariant factor
of `ab` (or 2 if `ab` is free): `ab/p·ab` is not 0, so a nonzero vector in the kernel of the exponent-sum matrix mod p exists. The
values on the eliminated generators follow from the stack.

**Method.** Characters of the abelianization modulo ``p``, linear algebra over ``F_{p}``.

**Reference.** Lyndon-Schupp II.1.
"""
function abelian_character(P0::Presentation, P::Presentation, stack, ab::AbelianGroup)
    p = isempty(ab.torsion) ? 2 : minimum(q for q in 2:ab.torsion[1] if ab.torsion[1] % q == 0)
    gs = [x for x in 1:P.ngens if P.alive[x]]
    col = Dict(x => k for (k, x) in enumerate(gs))
    R = zeros(Int, length(P.relators), length(gs))
    for (i, r) in enumerate(P.relators), g in r
        R[i, col[abs(g)]] += g > 0 ? 1 : -1
    end
    v = nullvector_mod(R, p)
    v === nothing && error("no nonzero character mod $p, but the abelianization is $ab")
    res = zeros(Int, P0.ngens)
    for (k, x) in enumerate(gs)
        res[x] = v[k]
    end
    for (x, w) in Iterators.reverse(stack)
        res[x] = mod(sum((g > 0 ? res[g] : -res[-g] for g in w); init = 0), p)
    end
    return p, res
end

"The rotation x -> x + r of the points 1..p, as a permutation: r ↦ rotation is a homomorphism Z/p → S_p."
rotation_perm(r::Integer, p::Integer) = [mod(j - 1 + r, p) + 1 for j in 1:p]

# ---- the unified certificate check -----------------------------------------------------------------------------------------

"""
    check_representation(P, images; context = "") -> nothing

Check that `images` (one permutation of 1..n per generator of `P`, the same n) defines a homomorphism from the group of `P` to ``S_{n}``
that is not trivial: every image is a permutation, every relator evaluates to the identity, and some image is not the identity.
Throws `ErrorException` otherwise. It proves the group of `P` nontrivial. It uses no group table, no Tietze code and no Smith form.

**Method.** Evaluation of the relators in a symmetric group.

**Reference.** Holt-Eick-O'Brien, Handbook of CGT, 9.1.
"""
function check_representation(P::Presentation, images::AbstractVector; context::AbstractString = "")
    length(images) == P.ngens || error("$context: $(length(images)) images for $(P.ngens) generators")
    P.ngens > 0 || error("$context: no generators, so no nontrivial image")
    perms = [collect(Int, p) for p in images]
    n = length(perms[1])
    for p in perms
        length(p) == n && sort(p) == collect(1:n) || error("$context: an image is not a permutation of 1..$n")
    end
    invs = [perm_inv(p) for p in perms]
    cur = zeros(Int, n)
    for r in P.relators
        is_identity_perm(eval_perm!(cur, r, perms, invs)) || error("$context: a relator is not sent to the identity")
    end
    any(!is_identity_perm, perms) || error("$context: every image is the identity")
    return nothing
end

# ---- the gate ---------------------------------------------------------------------------------------------------------------

"""
    simplified_component(c::Component; deadline = Inf) -> NamedTuple

The first steps of the gate on one component, shared with the universal cover (`universal_cover`): the presentation `P0` of the edge-path group, its copy `P` after the
greedy Tietze moves of `simplify!` (`moves` for replay, `stack` the eliminated generators with their words, for lifting), the sizes before (`original`) and after (`simp`),
and the abelianization `ab` of `P` (equal to that of `P0`: Tietze moves do not change it).

**Method.** Tietze simplification and abelianization.

**Reference.** Lyndon-Schupp II.2.
"""
function simplified_component(c::Component; deadline::Float64 = Inf)
    P0 = c.presentation
    original = size_summary(P0)
    P = copy(P0)
    moves, stack = simplify!(P; deadline)
    simp = size_summary(P)
    ab = abelianization(P)
    return (; P0, P, moves, stack, original, simp, ab)
end

"""
    gate_component(c::Component, index; budget, groups) -> ComponentResult

Simplify the presentation; trivial if no generator survives; nontrivial if the abelianization is nonzero (a character to ``\\mathbb{Z}/p``) or a
nontrivial homomorphism into one of `groups` is found; else unknown. A positive certificate is checked before it is returned.

**Method.** Tietze simplification, abelianization, finite-quotient search.

**Reference.** Lyndon-Schupp II.2, Holt-Eick-O'Brien 9.1.
"""
function gate_component(c::Component, index::Integer; budget::Budget = Budget(), groups = GATE_GROUPS, deadline::Float64 = Inf)
    t0 = time()
    (; P0, P, moves, stack, original, simp, ab) = simplified_component(c; deadline)
    outcome = :unknown; kind = "none"; method = ""; images = Vector{Int}[]; searched = String[]
    if simp.gens == 0
        outcome = :trivial; kind = "tietze"
    elseif !iszero(ab)
        p, res = abelian_character(P0, P, stack, ab)
        outcome = :nontrivial; kind = "perm"; method = "character Z/$p"
        images = [rotation_perm(r, p) for r in res]
    else
        for name in groups
            G = group_by_name(name)
            status, img = find_nontrivial_hom(P, G; budget)
            if status == :found
                full = [collect(1:G.degree) for _ in 1:P0.ngens]
                for (x, a) in img
                    full[x] = copy(G.elements[a])
                end
                invs = [perm_inv(f) for f in full]
                cur = zeros(Int, G.degree)
                for (x, w) in Iterators.reverse(stack)      # lift to the eliminated generators
                    full[x] = copy(eval_perm!(cur, w, full, invs)); invs[x] = perm_inv(full[x])
                end
                outcome = :nontrivial; kind = "perm"; method = name; images = full
                break
            end
            push!(searched, "$name:$status")
        end
    end
    kind == "perm" && check_representation(P0, images; context = "gate")      # the gate never emits a bad certificate
    kind == "tietze" || (moves = Tuple{Int,Int}[])
    return ComponentResult(index, length(c.vertices), original, simp, outcome, kind, moves, ab, method, images, searched,
                           presentation_sha256(P0), time() - t0)
end

"""
    pi1_gate(facets; budget, groups, deadline = Inf) -> GateResult

Run the gate on every connected component of the complex spanned by `facets`. `deadline` (a `time()` value) bounds the construction of the presentation and the Tietze
simplification (`DeadlineExceeded`); the search of finite quotients has its own `budget`.
"""
function pi1_gate(facets; budget::Budget = Budget(), groups = GATE_GROUPS, deadline::Float64 = Inf)
    comps = edge_path_presentations(facets; deadline)
    res = [gate_component(c, k; budget, groups, deadline) for (k, c) in enumerate(comps)]
    outcome = all(r -> r.outcome == :trivial, res) ? :trivial :
              any(r -> r.outcome == :nontrivial, res) ? :nontrivial : :unknown
    return GateResult(outcome, res)
end

"""
    certificate_dict(r::GateResult; facets_sha256 = nothing, provenance = Dict()) -> Dict

The JSON form of the certificate. It names the construction of the presentation (`construction`, see `EDGEPATH_CONSTRUCTION`) and
stores the hash of every component's original presentation.
"""
function certificate_dict(r::GateResult; facets_sha256 = nothing, provenance = Dict{String,Any}())
    comps = Any[]
    for c in r.components
        d = Dict{String,Any}("index" => c.index, "outcome" => String(c.outcome), "kind" => c.kind, "vertices" => c.nverts,
                             "presentation_sha256" => c.presentation_sha,
                             "original" => Dict(string(k) => v for (k, v) in pairs(c.original)),
                             "simplified" => Dict(string(k) => v for (k, v) in pairs(c.simplified)),
                             "abelianization" => group_dict(c.abelianization), "searched" => c.searched,
                             "seconds" => round(c.seconds; digits = 3))
        if c.kind == "tietze"
            d["moves"] = [[x, i] for (x, i) in c.moves]; d["moves_sha256"] = moves_sha256(c.moves)
        elseif c.kind == "perm"
            d["method"] = c.method; d["degree"] = length(c.images[1]); d["images"] = c.images
        end
        push!(comps, d)
    end
    hashes = String[moves_sha256(c.moves) for c in r.components if c.kind == "tietze"]
    return merge(Dict{String,Any}("schema" => CERT_SCHEMA, "construction" => EDGEPATH_CONSTRUCTION,
                                  "facets_sha256" => facets_sha256, "outcome" => String(r.outcome),
                                  "components" => comps, "moves_sha256" => bytes2hex(sha256(join(hashes, "\n")))),
                 provenance)
end

"""
    verify_certificate(facets, cert; smith = false) -> Symbol

Check a certificate (a JSON string, or an `AbstractDict` such as a `Dict` or a `JSON.Object`) against the facets and return the verified outcome. The edge-path
presentations are rebuilt from the facets by the construction the certificate names (it must be `EDGEPATH_CONSTRUCTION`), and each
component's presentation hash must equal the stored one, so the spanning tree and the generator and relator numbering are those the
certificate was made for. Then, per component,
- "tietze": the moves are replayed through `eliminate!`, which checks for each move that the generator is alive and occurs exactly
  once in the named relator; the replay must end with no generator and no relator; the move hash must match;
- "perm": `check_representation` on the rebuilt original relators: permutations, relators to the identity, some image not the
  identity;
- "none": nothing to check (unknown).
With `smith = true` the abelianization of the original presentation is also recomputed and compared with the stored one (a Smith
form of the original relation matrix: slow on large complexes). Throws `ErrorException` or `TietzeError` on any mismatch.

**Method.** Replay of Tietze moves, evaluation of relators in a symmetric group.

**Reference.** Lyndon-Schupp II.2, Holt-Eick-O'Brien 9.1.
"""
function verify_certificate(facets, cert; smith::Bool = false)
    cert = cert isa AbstractString ? JSON.parse(cert) : JSON.parse(JSON.json(cert))
    cert["schema"] == CERT_SCHEMA || error("unknown certificate schema $(cert["schema"])")
    cert["construction"] == EDGEPATH_CONSTRUCTION ||
        error("certificate was made with construction $(cert["construction"]), this code is $EDGEPATH_CONSTRUCTION")
    comps = edge_path_presentations(facets)
    length(cert["components"]) == length(comps) ||
        error("certificate has $(length(cert["components"])) components, the complex has $(length(comps))")
    outcomes = Symbol[]; tiet = String[]
    for (c, cc) in zip(comps, cert["components"])
        P0 = c.presentation
        ctx = "component $(cc["index"])"
        presentation_sha256(P0) == cc["presentation_sha256"] ||
            error("$ctx: the presentation rebuilt from the facets differs from the one the certificate was made for")
        kind = String(cc["kind"])
        if kind == "tietze"
            moves = [(Int(m[1]), Int(m[2])) for m in cc["moves"]]
            P = replay_moves(P0, moves)
            (nalive(P) == 0 && isempty(P.relators)) || error("$ctx: replay does not end with the empty presentation")
            moves_sha256(moves) == cc["moves_sha256"] || error("$ctx: move hash differs")
            push!(tiet, cc["moves_sha256"]); push!(outcomes, :trivial)
        elseif kind == "perm"
            check_representation(P0, [collect(Int, p) for p in cc["images"]]; context = ctx)
            push!(outcomes, :nontrivial)
        elseif kind == "none"
            push!(outcomes, :unknown)
        else
            error("unknown certificate kind $kind")
        end
        if smith
            AbelianGroup(cc["abelianization"]["free_rank"], collect(Int, cc["abelianization"]["torsion"])) == abelianization(P0) ||
                error("$ctx: stored abelianization differs from the recomputed one")
        end
    end
    outcome = all(==(:trivial), outcomes) ? :trivial : any(==(:nontrivial), outcomes) ? :nontrivial : :unknown
    String(cert["outcome"]) == String(outcome) || error("stored outcome $(cert["outcome"]) differs from verified $outcome")
    bytes2hex(sha256(join(tiet, "\n"))) == cert["moves_sha256"] || error("overall move hash differs")
    return outcome
end

"The abelianization of the whole complex (``H_{1}``): the direct sum over its components."
entry_abelianization(r::GateResult) = direct_sum([c.abelianization for c in r.components])

# ---- canonical and readable forms --------------------------------------------------------------------------------------------------------------------------------
import ..Teocalli: to_dict

"""
    to_dict(c::ComponentResult; run = false) -> Dict{String,Any}
    to_dict(g::GateResult; run = false) -> Dict{String,Any}

The canonical form of the gate's result: the outcome and per component the sizes of the presentation before and after the Tietze moves, the kind of the decision, the
abelianization, the method and the finite group searched, the hash of the move list and of the presentation (not the moves themselves). `run = true` adds the seconds.

**Method.** Serialisation of the typed result.
"""
function to_dict(c::ComponentResult; run::Bool = false)
    e = Dict{String,Any}("index" => c.index, "nverts" => c.nverts, "outcome" => String(c.outcome), "kind" => c.kind,
                         "original" => Dict{String,Any}("gens" => c.original.gens, "relators" => c.original.relators, "length" => c.original.length),
                         "simplified" => Dict{String,Any}("gens" => c.simplified.gens, "relators" => c.simplified.relators, "length" => c.simplified.length),
                         "moves" => length(c.moves), "moves_sha256" => moves_sha256(c.moves), "abelianization" => group_dict(c.abelianization), "method" => c.method,
                         "images" => [copy(x) for x in c.images], "searched" => copy(c.searched), "presentation_sha256" => c.presentation_sha)
    run && (e["seconds"] = c.seconds)
    return e
end
to_dict(g::GateResult; run::Bool = false) = Dict{String,Any}("outcome" => String(g.outcome), "components" => Any[to_dict(c; run) for c in g.components])

function Base.show(io::IO, ::MIME"text/plain", c::ComponentResult)
    print(io, "component ", c.index, " (", c.nverts, " vertices): pi_1 ", c.outcome === :trivial ? "is trivial" : c.outcome === :nontrivial ? "is not trivial" : "is undecided", " (", c.kind, ")\n",
          "  presentation ", c.original.gens, " generators, ", c.original.relators, " relators -> ", c.simplified.gens, " and ", c.simplified.relators, " after ", length(c.moves), " Tietze moves; abelianization ",
          sprint(show, MIME"text/plain"(), c.abelianization), isempty(c.method) ? "" : "; " * c.method)
end
function Base.show(io::IO, ::MIME"text/plain", g::GateResult)
    println(io, "pi_1 gate: ", g.outcome === :trivial ? "trivial" : g.outcome === :nontrivial ? "not trivial" : "undecided", " (", length(g.components), " component", length(g.components) == 1 ? "" : "s", ")")
    for (i, c) in enumerate(g.components)
        print(io, "  ", replace(sprint(show, MIME"text/plain"(), c), "\n" => "\n  "), i < length(g.components) ? "\n" : "")
    end
end
Base.show(io::IO, g::GateResult) = print(io, "GateResult(:", g.outcome, ", ", length(g.components), " components)")
