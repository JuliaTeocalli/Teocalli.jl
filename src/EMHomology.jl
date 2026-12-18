# SPDX-License-Identifier: GPL-3.0-or-later
# H_*(K(pi, n); Z) for a finitely generated abelian group pi. For pi = Z^r + Z/m_1 + ... + Z/m_s the space is K(Z, n)^r x K(Z/m_1, n) x ... x K(Z/m_s, n), the product the kill route
# already uses for its fibre (`fibre_kspace`, ProductGroups.jl), and the homology is that of the right bottom of its effective homology.
# Method: K(A + B, n) = K(A, n) x K(B, n) (a simplicial abelian group is the product of the simplicial groups of its summands) and the effective homology of the product by Eilenberg-Zilber; ref: May, Simplicial Objects
# in Algebraic Topology, Sections 17 and 23; Eilenberg and MacLane, Relations between homology and homotopy groups of spaces II, Ann. of Math. 60 (1954).

"""
    Zmod(m) -> AbelianGroup

The cyclic group ``\\mathbb{Z}/m`` (``m \\ge 2``); `Zmod(0)` is Z and `Zmod(1)` is the trivial group.
"""
Zmod(m::Integer) = m == 0 ? AbelianGroup(1, Int[]) : m == 1 ? AbelianGroup(0, Int[]) : m >= 2 ? AbelianGroup(0, [Int(m)]) : throw(ArgumentError("Zmod: m = $m should be 0 (Z), 1 or at least 2"))

em_group(pi::AbelianGroup) = pi
em_group(m::Integer) = Zmod(m)
function em_group(v::AbstractVector{<:Integer})
    # a list of cyclic orders (0 = Z): [0, 2, 4] is Z + Z/2 + Z/4
    all(>=(0), v) || throw(ArgumentError("em_homology: the orders $(collect(v)) should be 0 (Z) or positive"))
    return group_from_cyclic(count(==(0), v), [d for d in v if d > 1])
end

"""
    em_moduli(pi, factors = :primary) -> Vector{Int}

The factors of ``K(\\pi, n)`` as a product of K's: `0` for each copy of Z, then the cyclic factors, in this order (it fixes the shape of the product, so equal groups give equal products). `factors = :primary` splits every
invariant factor into its prime power factors (``\\mathbb{Z}/12 = \\mathbb{Z}/4 + \\mathbb{Z}/3``), sorted by prime and exponent; `:invariant` keeps the invariant factors (``\\mathbb{Z}/12`` is one factor).
"""
function em_moduli(pi::AbelianGroup, factors::Symbol = :primary)
    factors in (:primary, :invariant) || throw(ArgumentError("em_homology: factors = $(repr(factors)) is not :primary or :invariant"))
    ms = zeros(Int, pi.free_rank)
    if factors === :invariant
        append!(ms, pi.torsion)
    else
        pp = Tuple{Int,Int}[]
        for d in pi.torsion, (p, e) in prime_factors(d)
            push!(pp, (p, e))
        end
        sort!(pp)
        append!(ms, [p^e for (p, e) in pp])
    end
    return ms
end

"""
    EMHomologyResult

`degrees[q + 1]` is the result for degree `q = 0..maxdeg` of ``H_{q}``(K(``\\pi``, `n`); Z). `moduli` are the factors of the product that was built (`factors` says how ``\\pi`` was split), `budget` and `exec` what the run was under,
`provenance` the record of `teocalli_provenance`, `saved_data` the records of the loads and saves of the store (`saved_em_data`).
"""
struct EMHomologyResult
    pi::AbelianGroup
    n::Int
    maxdeg::Int
    factors::Symbol
    moduli::Vector{Int}
    degrees::Vector{HomologyDegree}
    budget::ResourceBudget
    provenance::Dict{String,Any}
    exec::Union{Nothing,ExecutionConfig}
    saved_data::Vector{Dict{String,Any}}          # the loads and saves of saved data (empty unless `exec.saved_em_data`); in `to_dict(; run = true)` only
end

"``H_{q}`` of the result as a group (`nothing` if that degree was not computed)."
function homology_group(r::EMHomologyResult, q::Integer)
    0 <= q <= r.maxdeg || throw(ArgumentError("homology_group: degree $q is not in 0:$(r.maxdeg)"))
    d = r.degrees[q + 1]
    return d.status === :computed ? d.group : nothing
end

# the space K(Z^r + ..., n) of the moduli: the point for no factor, else the product of the factors (shared between calls, as for the kill)
em_space_of(moduli::AbstractVector{<:Integer}, n::Integer) = fibre_kspace(moduli, n)

"""
    em_homology(pi, n, maxdeg; identities = :off, factors = :primary, exec = nothing, budget = nothing, on_degree = nothing, verbose = true) -> EMHomologyResult

``H_{q}(K(\\pi, n);\\, \\mathbb{Z})`` for q = 0..maxdeg, ``\\pi`` a finitely generated abelian group (an `AbelianGroup`, `Zmod(m)`, an integer m for Z (0) or ``\\mathbb{Z}/m``, or a list of cyclic orders `[0, 2, 4]` for ``\\mathbb{Z} + \\mathbb{Z}/2 + \\mathbb{Z}/4``) and ``n \\ge 1``. Without
keywords: `em_homology(Zmod(2), 3, 10)`.

The group is split into cyclic factors (`factors = :primary`: prime powers, `:invariant`: the invariant factors) and ``K(\\pi, n)`` is the product of the factors' ``K(\\mathbb{Z} or \\mathbb{Z}/m, n)``, whose effective homology is the tensor
product of the factors' through the Eilenberg-Zilber reduction; the homology is that of the right bottom of the effective homology, degree by degree (so a stop keeps the degrees before it). The result does not depend on
the number of workers, nor on `factors` (checked by the tests, as the splitting theorem).

`identities = :off | :sampled | :all` runs the seven identities of the reductions of the effective homology on the degrees computed (`:sampled` on 20 generators per degree). `exec` is an `ExecutionConfig`
(memory, time, workers); a degree that does not fit is `:over_budget`, with the degrees before it kept. `on_degree(d)` is called with each `EMHomologyDegree`.

**Method.** ``K(A \\oplus B, n) = K(A, n) \\times K(B, n)``, effective homology of a product by Eilenberg-Zilber.

**Reference.** May, Simplicial Objects in Algebraic Topology, Sections 17 and 23.

**Example**
```julia
julia> em_homology(Zmod(2), 2, 6)
H_*(K(Z/2, 2); Z), degrees 0..6
  H_0 = Z
  H_1 = 0
  H_2 = Z/2
  H_3 = 0
  H_4 = Z/4
  H_5 = Z/2
  H_6 = Z/2
```

References: Eilenberg and MacLane, Ann. of Math. 60 (1954); Serre, Comment. Math. Helv. 27 (1953); Cartan, Seminaire H. Cartan 7 (1954/55); the mod-p Betti numbers are checked against them in `test/em_homology_series.jl`.
"""
function em_homology(pi_, n::Integer, maxdeg::Integer; identities::Symbol = :off, identity_sample::Integer = 20, identity_seed::Integer = 0, factors::Symbol = :primary,
                       exec::Union{Nothing,ExecutionConfig} = nothing, budget::Union{Nothing,ResourceBudget} = nothing, on_degree = nothing,
                       verbose::Bool = true, progress_io::IO = stderr)
    pi = em_group(pi_)
    n >= 1 || throw(ArgumentError("em_homology: n = $n should be at least 1"))
    maxdeg >= 0 || throw(ArgumentError("em_homology: maxdeg = $maxdeg should not be negative"))
    identities in (:off, :sampled, :all) || throw(ArgumentError("em_homology: identities $(repr(identities)) is not :off, :sampled or :all"))
    identity_sample > 0 || throw(ArgumentError("em_homology: identity_sample = $identity_sample should be positive"))
    moduli = em_moduli(pi, factors)
    cfg = exec === nothing ? default_execution() : exec
    scheduler_hint(cfg)
    run_exec = budget === nothing ? cfg : nothing
    budget === nothing && (budget = resource_budget(cfg))
    started = time_ns()
    progress = Progress(progress_io, verbose, started)
    label = sprint(show, MIME"text/plain"(), pi)
    K = nothing
    checked = Ref(-1)
    width = Threads.Atomic{Int}(1)
    group_of = (q, checks) -> begin
        isempty(moduli) && return q == 0 ? AbelianGroup(1, Int[]) : AbelianGroup(0, Int[])          # K(0, n) is a point
        K === nothing && (K = em_space_of(moduli, n); saved_attach!(K, moduli, n))
        g = homology_group(K.effective_equivalence.right_complex, q)
        identity_checks!(checks, K.effective_equivalence, q, identities, identity_sample, identity_seed, checked)
        return g
    end
    degrees = HomologyDegree[]
    _, saved_data = with_saved_em_data(cfg, maxdeg) do
    with_execution(cfg) do
    with_budget(budget; started_ns = started) do
    Base.ScopedValues.with(ACTIVE_WIDTH => width) do
        append!(degrees, homology_degree_loop(group_of, maxdeg, budget, started, progress, "K($label, $n)", on_degree, width))
    end
    end
    end
    end
    cancel_requested() && clear_cancel!()
    return EMHomologyResult(pi, Int(n), Int(maxdeg), factors, moduli, degrees, budget, teocalli_provenance(), run_exec, saved_data)
end

"""
    to_dict(r::EMHomologyResult; run = false) -> Dict{String,Any}
    to_dict(d::EMHomologyDegree; run = false) -> Dict{String,Any}

The canonical form of a result (schema `teocalli-em-homology/1`; with `run = true`, `teocalli-em-homology-run/1` with the cost, the budget, the configuration and the provenance): the group ``\\pi``, `n`, `maxdeg`, `factors` and per
degree the `status` and `group`. It depends on the input and the options only, not on the machine, the workers or the time; `canonical_json` of it is byte-identical for equal inputs.
"""
function to_dict(r::EMHomologyResult; run::Bool = false)
    machine = get(r.provenance, "machine", Dict{String,Any}())
    out = Dict{String,Any}("schema" => run ? "teocalli-em-homology-run/1" : "teocalli-em-homology/1", "pi" => group_dict(r.pi), "n" => r.n, "maxdeg" => r.maxdeg, "factors" => String(r.factors),
                           "moduli" => copy(r.moduli), "degrees" => Dict{String,Any}(string(d.q) => to_dict(d; run, machine) for d in r.degrees))
    if run
        out["budget"] = Dict{String,Any}("seconds" => isfinite(r.budget.seconds) ? r.budget.seconds : nothing, "bytes" => r.budget.bytes)
        r.exec === nothing || (out["exec"] = to_dict(r.exec))
        out["provenance"] = r.provenance
        isempty(r.saved_data) || (out["saved_data"] = deepcopy(r.saved_data))
    end
    return out
end

em_stop_advice(r::EMHomologyResult, d::HomologyDegree) = homology_stop_advice(r.exec, r.budget, d)

function Base.show(io::IO, r::EMHomologyResult)
    done = count(d -> d.status === :computed, r.degrees)
    print(io, "EMHomologyResult(K(", r.pi, ", ", r.n, "), H_0..H_", r.maxdeg, ": ", done, " of ", length(r.degrees), " computed)")
end
function Base.show(io::IO, ::MIME"text/plain", r::EMHomologyResult)
    println(io, "H_*(K(", sprint(show, MIME"text/plain"(), r.pi), ", ", r.n, "); Z), degrees 0..", r.maxdeg)
    show_homology_degrees(io, r.degrees, d -> em_stop_advice(r, d))
    done = filter(d -> d.status === :computed, r.degrees)
    isempty(done) || print(io, "  (Teocalli ", get(r.provenance, "teocalli_commit", "?"), ")")
end
