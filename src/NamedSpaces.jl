# SPDX-License-Identifier: GPL-3.0-or-later
# Named spaces and spaces from facets: real_projective_space(n) and the stunted projective space stunted_projective_space(n, m), complex_projective_space(n), quaternionic_projective_space(n), em_space(pi, n), facet_space, and the reader of
# Lutz's file format (read_lutz, lutz_spaces).

"A canonical text of a list of facets (sorted vertex lists, sorted), whose sha256 identifies it."
canonical_facets(facets) = sort!([sort!(collect(Int, f)) for f in facets])
facets_digest(fs::AbstractVector) = bytes2hex(sha256(join((join(f, ",") for f in fs), "\n")))

"""
    facet_space(facets; model = :contractible, name = "", recipe) -> Space
    facet_space(path; model = :contractible) -> Space

The space of the simplicial complex with the given maximal faces (lists of vertex labels), or of the facets of a canonical facet file (one facet
per line, comma-separated). Its simplicial set is `input_model(facets, model)` (`:contractible`: one vertex, the fewest simplices); the facets are
kept, so that `homotopy_groups` runs the ``\\pi_{1}`` gate on them, and the ``\\pi_{1}`` status of the space is the gate's outcome (computed when first asked for).

**Method.** The reduced models (`input_model`, InputModels.jl) and the ``\\pi_{1}`` gate (`Pi1.pi1_gate`).
"""
function facet_space(facets::AbstractVector{<:AbstractVector{<:Integer}}; model::Symbol = :contractible, name::AbstractString = "",
                     recipe::Union{Nothing,AbstractVector} = nothing, facets_sha256::Union{Nothing,AbstractString} = nothing)
    fs = canonical_facets(facets)
    isempty(fs) && throw(ArgumentError("facet_space: no facets"))
    X = input_model(fs, model; name)
    nm = isempty(name) ? "complex($(length(fs)) facets)" : String(name)
    pi1 = function ()
        o = Pi1.pi1_gate(fs).outcome
        return o === :trivial ? :trivial : o === :nontrivial ? :nontrivial : :unknown
    end
    rec = recipe === nothing ? Any["facets", facets_digest(fs), length(fs)] : recipe
    return Space(X; name = nm, recipe = rec, pi1, facets = fs, model, facets_sha256)
end
function facet_space(path::AbstractString; model::Symbol = :contractible, name::AbstractString = splitext(basename(path))[1])
    return facet_space(read_facets(path); model, name, facets_sha256 = facets_sha256(path))
end

"""
    real_projective_space(n) -> Space
    stunted_projective_space(n, m) -> Space

The real projective space ``\\mathbb{RP}^{n}`` (``n \\ge 1``), and the stunted projective space ``\\mathbb{RP}^{n}/\\mathbb{RP}^{m}`` (``0 \\le m < n``; `m = 0` is ``\\mathbb{RP}^{n}``): the simplicial set with
one nondegenerate simplex in each dimension `0` and `m+1 .. n`, the `n`-skeleton of the bar model of BZ/2 (the bar construction
``W(\\mathbb{Z}/2) = K(\\mathbb{Z}/2, 1)`` truncated), quotiented by its `m`-skeleton. Its chain complex is the cellular one: `d e_k = 2 e_(k-1)` for
even `k > m + 1`, zero otherwise. ``\\mathbb{RP}^{n}`` has ``\\pi_{1} = \\mathbb{Z}/2`` (Z for n = 1), ``\\mathbb{RP}^{n}/\\mathbb{RP}^{m}`` with ``m \\ge 1`` is simply connected.

The simplicial set is `real_projective_bar_model(m + 1, n + 1)`: dimensions 0 and m + 1 .. n.
"""
function stunted_projective_space(n::Integer, m::Integer)
    n >= 1 || throw(ArgumentError("stunted_projective_space: n = $n should be at least 1"))
    0 <= m < n || throw(ArgumentError("stunted_projective_space: m = $m should satisfy 0 <= m < n = $n (RP^n/RP^m)"))
    m == 0 && return real_projective_space(n)
    X = real_projective_bar_model(m + 1, n + 1)
    return Space(X; name = "RP^$n/RP^$m", recipe = Any["stunted_projective_space", Int(n), Int(m)], pi1 = :trivial)
end
"""
    real_projective_space(n) -> Space

The real projective space ``\\mathbb{RP}^{n}``, ``n \\ge 1``, as a finite simplicial set (the simplicial model of the quotient of the ``n``-sphere by the antipodal map), with ``\\pi_1 = \\mathbb{Z}/2`` for ``n \\ge 2``.

**Method.** The minimal simplicial model of the real projective space on the ordered vertices ``1, \\dots, n + 1``.

**Reference.** Hatcher, Algebraic Topology, Section 2.2 (the cellular structure of ``\\mathbb{RP}^{n}``).
"""
function real_projective_space(n::Integer)
    n >= 1 || throw(ArgumentError("real_projective_space: n = $n should be at least 1"))
    return Space(real_projective_bar_model(1, n + 1); name = "RP^$n", recipe = Any["real_projective_space", Int(n)], pi1 = :nontrivial)
end

"""
    complex_projective_space(n) -> Space

The complex projective space ``\\mathbb{CP}^{n}``: `complex_projective_space(1)` is the 2-sphere, `complex_projective_space(2)` the 9-vertex ``\\mathbb{CP}^{2}_{9}`` of Kuhnel and Banchoff (1983; `CP2_9_TABLE`), `complex_projective_space(3)` the
30-vertex ``\\mathbb{CP}^{3}_{30}`` of Bagchi and Datta (2012; `CP3_30_BASIC`), both as `facet_space`s (reduced by `input_model`). No small published triangulation of
``\\mathbb{CP}^{n}`` for ``n \\ge 4`` is embedded, so those throw an `ArgumentError`.

**Method.** Published minimal triangulations (see Triangulations.jl for the references).
"""
function complex_projective_space(n::Integer)
    n == 1 && return Space(sphere(2); name = "CP^1", recipe = Any["complex_projective_space", 1], pi1 = :trivial)
    n == 2 && return facet_space(cp2_9_facets(); name = "CP^2", recipe = Any["complex_projective_space", 2])
    n == 3 && return facet_space(cp3_30_facets(); name = "CP^3", recipe = Any["complex_projective_space", 3])
    throw(ArgumentError("complex_projective_space: CP^$n is not available: Teocalli embeds published triangulations of CP^2 (9 vertices, Kuhnel-Banchoff) and CP^3 " *
                        "(30 vertices, Bagchi-Datta) only; give a triangulation with `facet_space` or `lutz_spaces`"))
end

"""
    quaternionic_projective_space(n) -> Space

The quaternionic projective space ``\\mathbb{HP}^{n}``: `quaternionic_projective_space(1)` is the 4-sphere, `quaternionic_projective_space(2)` the 15-vertex triangulation ``M^{8}_{15}`` of Brehm and Kuhnel (1992), proved PL
homeomorphic to ``\\mathbb{HP}^{2}`` by Gorodkov (2019) (`hp2_15_facets`), as a `facet_space`. Larger `n` throw an `ArgumentError`.

**Method.** A published minimal triangulation (see Triangulations.jl for the references).
"""
function quaternionic_projective_space(n::Integer)
    n == 1 && return Space(sphere(4); name = "HP^1", recipe = Any["quaternionic_projective_space", 1], pi1 = :trivial)
    n == 2 && return facet_space(hp2_15_facets(); name = "HP^2", recipe = Any["quaternionic_projective_space", 2])
    throw(ArgumentError("quaternionic_projective_space: HP^$n is not available: Teocalli embeds the 15-vertex HP^2 of Brehm-Kuhnel only; give a triangulation with `facet_space` or `lutz_spaces`"))
end

"""
    em_space(pi, n) -> Space

The Eilenberg-MacLane space ``K(\\pi, n)`` of a finitely generated abelian group ``\\pi`` (an `AbelianGroup`, an order `m` for ``\\mathbb{Z}/m`` with `0` for Z, or a list
of orders as for `em_homology`), ``n \\ge 1``, as a simplicial abelian group (a product of K(Z, n) and ``K(\\mathbb{Z}/m, n)`` factors, prime powers
split) with its effective homology. It is infinite: its invariants use the effective homology.

**Method.** ``K(A \\oplus B, n) = K(A, n) \\times K(B, n)``, the product with the Eilenberg-Zilber effective homology (as `em_homology`).

**Reference.** May, Simplicial Objects in Algebraic Topology, Sections 17 and 23.
"""
function em_space(pi_, n::Integer)
    n >= 1 || throw(ArgumentError("em_space: n = $n should be at least 1"))
    G = em_group(pi_)
    name = "K($(sprint(show, G)),$n)"
    moduli = em_moduli(G)
    isempty(moduli) && return Space(point_simplicial_set(); name, recipe = Any["em_space", to_dict(G), Int(n)], pi1 = :trivial)
    K = em_space_of(moduli, n)
    return Space(K.group.set; name, recipe = Any["em_space", to_dict(G), Int(n)], chains = K.chains, effective_equivalence = K.effective_equivalence, structural = true,
                 pi1 = n >= 2 ? :trivial : :nontrivial)
end

# ---- Lutz's file format ----

"""
    parse_lutz(text; source = "") -> Vector{Pair{String,Vector{Vector{Int}}}}
    read_lutz(path) -> Vector{Pair{String,Vector{Vector{Int}}}}

The complexes of a file in the format of F. H. Lutz's library of triangulations (The Manifold Page): one or more blocks `name=[[1,2,3],[1,2,4],...]`,
each the facets of one complex as lists of vertex labels (positive integers), a block may span lines and whitespace is free; a block without
`name=` is named after the file and its position. Returns `name => facets` in the order of the file. Malformed input (a missing bracket or
comma, a label that is not a positive integer, an empty facet or complex, a name used twice) is an `ArgumentError` naming the line. The data is
read as given: nothing of Lutz's library is part of Teocalli.

**Method.** A reader of the bracket-list format of the files of F. H. Lutz's library of triangulations (The Manifold Page, TU Berlin).
"""
function parse_lutz(text::AbstractString; source::AbstractString = "")
    b = codeunits(text)
    n = length(b)
    pos = 1
    line(k) = 1 + count(==(UInt8('\n')), view(b, 1:min(k, n) - 1))
    where_(k) = isempty(source) ? "line $(line(k))" : "$source, line $(line(k))"
    fail(k, msg) = throw(ArgumentError("read_lutz: $msg ($(where_(k)))"))
    iswsp(c) = c == UInt8(' ') || c == UInt8('\t') || c == UInt8('\n') || c == UInt8('\r')
    skip() = (while pos <= n && iswsp(b[pos]); pos += 1; end)
    function expect(c::Char)
        skip()
        (pos <= n && b[pos] == UInt8(c)) || fail(pos, pos > n ? "the input ends where '$c' is expected" : "'$c' expected, found '$(Char(b[pos]))'")
        pos += 1
    end
    function integer()
        skip()
        s = pos
        while pos <= n && UInt8('0') <= b[pos] <= UInt8('9'); pos += 1; end
        pos > s || fail(s, pos > n ? "the input ends where a vertex label is expected" : "a vertex label (a positive integer) expected, found '$(Char(b[s]))'")
        v = tryparse(Int, String(b[s:pos - 1]))
        (v === nothing || v < 1) && fail(s, "the vertex label $(String(b[s:pos - 1])) is not a positive integer that fits in Int")
        return v
    end
    out = Pair{String,Vector{Vector{Int}}}[]
    seen = Set{String}()
    stem = isempty(source) ? "complex" : splitext(basename(source))[1]
    while true
        skip()
        pos > n && break
        start = pos
        name = ""
        if b[pos] != UInt8('[')
            while pos <= n && b[pos] != UInt8('=') && b[pos] != UInt8('[') && b[pos] != UInt8('\n'); pos += 1; end
            (pos <= n && b[pos] == UInt8('=')) || fail(start, "a block `name=[[...],...]` expected")
            name = strip(String(b[start:pos - 1]))
            isempty(name) && fail(start, "an empty name before '='")
            pos += 1
        end
        isempty(name) && (name = "$(stem)_$(length(out) + 1)")
        name in seen && fail(start, "the name $name is used twice")
        push!(seen, name)
        expect('[')
        facets = Vector{Int}[]
        while true
            skip()
            pos <= n && b[pos] == UInt8(']') && (isempty(facets) ? fail(pos, "the complex $name has no facet") : (pos += 1; break))
            expect('[')
            f = Int[integer()]
            while true
                skip()
                pos > n && fail(pos, "the input ends inside a facet of $name")
                b[pos] == UInt8(']') && (pos += 1; break)
                expect(',')
                push!(f, integer())
            end
            allunique(f) || fail(pos - 1, "a facet of $name repeats a vertex: $f")
            push!(facets, f)
            skip()
            pos > n && fail(pos, "the input ends inside the complex $name (']' expected)")
            if b[pos] == UInt8(',')
                pos += 1
            elseif b[pos] == UInt8(']')
                pos += 1
                break
            else
                fail(pos, "',' or ']' expected after a facet of $name, found '$(Char(b[pos]))'")
            end
        end
        push!(out, String(name) => facets)
    end
    isempty(out) && throw(ArgumentError("read_lutz: no complex in $(isempty(source) ? "the input" : source)"))
    return out
end
"""
    read_lutz(path) -> Vector{Pair{String,Vector{Vector{Int}}}}

[`parse_lutz`](@ref) applied to the file at `path`.

**Method.** Reads the file and parses it with `parse_lutz`.

**Reference.** F. H. Lutz, The Manifold Page, TU Berlin (the file format).
"""
read_lutz(path::AbstractString) = parse_lutz(read(path, String); source = path)

"""
    lutz_spaces(path; model = :contractible) -> Vector{Space}

The spaces (`facet_space`) of the complexes of a file in Lutz's format (`read_lutz`), named as in the file.
"""
lutz_spaces(path::AbstractString; model::Symbol = :contractible) = [facet_space(fs; model, name = nm) for (nm, fs) in read_lutz(path)]

# ---- the invariants on spaces ----

"""
    homotopy_groups(S::Space, n; effective = :auto, kw...) -> HomotopyResult

The homotopy groups ``\\pi_{k}(S)`` for ``k = 2, \\dots, n``, by the Whitehead tower, for any space built by the constructions. The keywords are those of `homotopy_groups` on a simplicial set: `route`, `exec`, `budget`, `identities`, `on_degree`, `verbose`, and so on.

What happens depends on how `S` was built:
- A space given by facets (`facet_space`, `complex_projective_space(2)`, `quaternionic_projective_space(2)`, ...) takes the facet route: the ``\\pi_{1}`` gate, then `input_model`.
- A space given by facets with a finite nontrivial fundamental group goes through its universal cover (`via = :cover`, or `via = :wedge` for a 2-complex; see the facets method).
- A space without facets whose fundamental group is known to be nontrivial (`pi1_status`) has every degree `:not_computed`, with the reason.
- Otherwise the tower runs on the set. `pi1` is recorded as `trivial (construction)` or, when unknown, `assumed`. (``H_{1} = 0`` is checked; ``\\pi_{1} = 0`` is not.)

`effective = :direct` uses the finite chain complex, the default for a finite space. `effective = :structural` uses the effective homology that the space carries. It is the default, and the only route, for an infinite space: ``K(\\pi, n)``, and products and wedges with one.
"""
function homotopy_groups(S::Space, n::Integer; effective::Symbol = :auto, route::Symbol = :product, budget::Union{Nothing,ResourceBudget} = nothing,
                         exec::Union{Nothing,ExecutionConfig} = nothing, on_degree = nothing, name::AbstractString = S.name, kw...)
    effective in (:auto, :direct, :structural) || throw(ArgumentError("homotopy_groups: effective = $(repr(effective)) is not :auto, :direct or :structural"))
    if S.facets !== nothing && effective !== :structural
        return homotopy_groups(S.facets, n; model = S.model, route, budget, exec, on_degree, name, facets_sha256 = S.facets_sha256, kw...)
    end
    n >= 2 || throw(ArgumentError("homotopy_groups: n = $n should be at least 2"))
    p = pi1_status(S)
    if p === :nontrivial
        budget === nothing && (budget = resource_budget(exec === nothing ? default_execution() : exec))
        reason = "the fundamental group of $(S.name) is not trivial (known from its construction), so the space is not simply connected and the Whitehead tower does not apply to it. Universal covers are taken for spaces given by facets (`facet_space`), not for a construction without them"
        degs = HomotopyDegree[not_reached(k, route, reason) for k in 2:Int(n)]
        on_degree === nothing || foreach(on_degree, degs)
        return HomotopyResult(String(name), nothing, nothing, "nontrivial", Int[], Int(n), route, budget, degs, teocalli_provenance(), nothing, exec)
    end
    pi1 = p === :trivial ? "trivial (construction)" : "assumed"
    counts = is_finite(S) ? simplex_counts(S) : Int[]
    direct = effective === :direct || (effective === :auto && is_finite(S))
    direct && !is_finite(S) && throw(ArgumentError("homotopy_groups: $(S.name) is not finite, so it has no direct route; use effective = :auto or :structural"))
    direct && return homotopy_groups(S.set, n; route, budget, exec, on_degree, name, pi1, counts, kw...)
    return homotopy_groups(S.set, n; effective_equivalence = effective_homology(S), route, budget, exec, on_degree, name, pi1, counts, kw...)
end
