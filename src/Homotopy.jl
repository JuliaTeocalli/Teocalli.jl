# SPDX-License-Identifier: GPL-3.0-or-later
# The Whitehead tower driver: the homotopy groups of a simply connected finite simplicial set, degree by degree, as typed abelian groups with the
# provenance of each degree.
# Method: the Whitehead tower and the Hurewicz theorem; ref: Whitehead, Elements of Homotopy Theory, IX; Hatcher, Algebraic Topology, Theorem 4.32.
#
# Design: (1) the groups are typed (`AbelianGroup`), never parsed from printed homology; (2) the default route kills all of pi_k in one stage, with the
# product K(pi_k, k - 1) = K(Z, k - 1)^r x prod K(Z/m_i, k - 1) and the product twisting function (`kill_group`); `route = :summand` builds one stage per
# cyclic summand; (3) H_k of the last stage is always computed, so pi_k is never left empty (also not after a torsion kill with pi_{k-1} = 0); (4) a time and
# memory budget per run, cooperative, with the status `over_budget` and its `limit`; (5) no separate step that kills by epimorphisms (see `whitehead_base`);
# (6) the input is any reduced simplicial set with H_1 = 0, in practice the contractible model of a canonical input, not only the 1-reduced ones.
#
# The cost of degree k is that of the Whitehead tower up to H_k: the kill of degree k - 1 is done at the start of degree k, so `cumulative_seconds` at the end of
# degree k is what a run for degree k alone measures (from scratch).

"""
    StageRecord

What the tower says about the stage ``X\\langle k\\rangle`` used to compute ``\\pi_{k}``:`k`, the `stage` index in the tower and the `route`; `killed`, one entry per stage built since the previous degree, with
the degree `n` that was killed, the `moduli` of the summands (0 for Z) and the killed group (empty for the first degree); `cocycle_hash`, the SHA-256 of the cocycles that represent the generators of the
killed group (degree, moduli, the values on every generator of the effective complex of the previous stage; `nothing` for the first degree); `homology`, the groups `H_1, .., H_j` of the stage, with
`j = k` (what the tower computes anyway) or `j = N + 1` with `tower_homology = :full`. ``H_{i} = 0`` for `0 < i < k` and ``H_{k} = \\pi_{k}`` hold by construction and are checked in the tests.

**Method.** The stages of the Whitehead tower and the Hurewicz theorem.

**Reference.** Whitehead, Elements of Homotopy Theory, IX (the tower); Hatcher, Algebraic Topology, Theorem 4.32 (Hurewicz).
"""
struct StageRecord
    k::Int
    stage::Int
    route::Symbol
    killed::Vector{NamedTuple{(:stage, :n, :moduli, :group),Tuple{Int,Int,Vector{Int},AbelianGroup}}}
    cocycle_hash::Union{Nothing,String}
    homology::Vector{AbelianGroup}
end

"The group with the given moduli of cyclic summands (0 for Z)."
moduli_group(moduli::AbstractVector{<:Integer}) = AbelianGroup(count(iszero, moduli), sort!(Int[m for m in moduli if m != 0]))

"""
    cocycle_hash(H::Homology) -> String

SHA-256 (hex) of the cocycles of `H`: its degree, its moduli, and for every summand the values of its cocycle on every generator. The same class computed twice gives the same hash.
"""
function cocycle_hash(H::Homology)
    io = IOBuffer()
    print(io, "teocalli-cocycles/1\n", H.degree, "\n", join(H.moduli, ","), "\n")
    for phi in H.cocycles
        print(io, phi.degree, ":", phi.modulus, ":", join(phi.vals, ","), "\n")
    end
    return bytes2hex(sha256(take!(io)))
end

"""
    HomotopyDegree

The result for one degree ``k``.

`status` is one of
- `:computed`, with `group` the group ``\\pi_{k}``;
- `:over_budget`, with `limit` `:time` or `:memory`;
- `:interrupted`: a cancellation or Ctrl-C stopped this degree or came before it;
- `:overflow`: an integer overflow outside the linear algebra, or a result that does not fit `Int` (`reason` says where);
- `:not_computed`: not reached, or the ``\\pi_{1}`` gate said no;
- `:limitation`: the perturbation series of the effective homology of a stage over a base that is not 1-reduced exceeded its bound (`reason` names the stage).

**Cost.** `seconds` is the cost of this degree (the kill of degree ``k - 1`` and ``H_{k}``), and `cumulative_seconds` the time since the start of the run. `peak_rss` is the peak memory of the process in bytes, as `memory_measure()` counts it. `peak_heap` is the live heap after a GC at the end of the degree. `peak_live` is the largest reading of the collector's live bytes during the degree (`budget_peak_live`, an upper bound; 0 if no memory check ran).

**Stage.** `stage` is the index of the stage of the tower, `stage_homology` its ``H_{1}, \\dots, H_{k}``, and `homology` the full `Homology` of ``H_{k}``, with representative cycles and cocycles (not serialised). `record` is the `StageRecord` of the stage: what was killed to make it, a hash of the cocycles, and its homology.

**Coefficients and checks.** `coefficients` is the width the linear algebra needed (`:Int`, `:Int128` or `:BigInt`; see Coefficients.jl). `checks` holds the checks run on the degree. It is empty unless `homotopy_groups` was called with `identities = :sampled` or `:all` (see `stage_checks`).
"""
struct HomotopyDegree
    k::Int
    status::Symbol
    group::Union{Nothing,AbelianGroup}
    limit::Union{Nothing,Symbol}
    reason::String
    seconds::Float64
    cumulative_seconds::Float64
    peak_rss::Int
    peak_heap::Int
    peak_live::Int
    stage::Int
    stage_homology::Vector{AbelianGroup}
    route::Symbol
    homology::Union{Nothing,Homology}
    checks::Dict{String,Any}
    record::Union{Nothing,StageRecord}
    coefficients::Symbol                           # the widest width of the linear algebra this degree needed: :Int, :Int128 or :BigInt
end
HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology, checks, record) =
    HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology, checks, record, :Int)
HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology, checks) =
    HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology, checks, nothing, :Int)
HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology) =
    HomotopyDegree(k, status, group, limit, reason, seconds, cumulative_seconds, peak_rss, peak_heap, peak_live, stage, stage_homology, route, homology, Dict{String,Any}(), nothing, :Int)

"""
    HomotopyResult

The result of `homotopy_groups`.

- `degrees[k - 1]` is the result for degree ``k = 2, \\dots, n``, a `HomotopyDegree`.
- `pi1` is the outcome of the ``\\pi_{1}`` gate: `"trivial"`, `"nontrivial"`, `"unknown"`, or `"assumed"` when a simplicial set was given.
- `counts` are the nondegenerate counts of the model, `provenance` is the record of `teocalli_provenance`, and `last_stage` is the last stage built.
- `method` is empty when the tower ran on the input. For an input with a finite nontrivial fundamental group it records the route (`"universal_cover"` or `"wedge"`) and the cover (`to_dict` of a `UniversalCover`), so a result says on which space the tower ran.

In that case the groups are those of ``X``, because ``\\pi_{k}(X)`` is ``\\pi_{k}`` of its universal cover for ``k \\ge 2``.
"""
struct HomotopyResult
    name::String
    facets_sha256::Union{Nothing,String}
    model::Union{Nothing,Symbol}
    pi1::String
    counts::Vector{Int}
    n::Int
    route::Symbol
    budget::ResourceBudget
    degrees::Vector{HomotopyDegree}
    provenance::Dict{String,Any}
    last_stage::Union{Nothing,WhiteheadStage}      # the last stage of the tower (its `prev` chain is the whole tower), for checks after the run
    exec::Union{Nothing,ExecutionConfig}            # the configuration the run was started under (`nothing` when a `budget` was given explicitly)
    saved_data::Vector{Dict{String,Any}}            # the loads and saves of saved K(pi, n) data (empty unless `exec.saved_em_data`); in `to_dict(; run = true)` only
    method::Dict{String,Any}                        # how the groups were reached when not directly:`via = :cover` or `:wedge`, the cover and its certificates; empty for a simply connected input
end
HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage, exec, saved_data) =
    HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage, exec, saved_data, Dict{String,Any}())
HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage, exec) =
    HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage, exec, Dict{String,Any}[])
HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage) =
    HomotopyResult(name, facets_sha256, model, pi1, counts, n, route, budget, degrees, provenance, last_stage, nothing)

"The group of degree `k` of a result, or `nothing` if it was not computed."
function homotopy_group(r::HomotopyResult, k::Integer)
    1 < k <= r.n || throw(ArgumentError("homotopy_group: degree $k is outside 2..$(r.n)"))
    d = r.degrees[k - 1]
    return d.status === :computed ? d.group : nothing
end

# status strings of the record schema:computed, over_budget (with `limit` memory | time), interrupted, overflow, not_computed, limitation
record_status(d::HomotopyDegree) = String(d.status)

"The values of a check record without its timings (canonical form)."
function canonical_checks(c)
    c isa AbstractDict && return Dict{String,Any}(String(k) => canonical_checks(v) for (k, v) in c if String(k) != "seconds")
    c isa AbstractVector && return Any[canonical_checks(x) for x in c]
    return c
end

"""
    to_dict(r::HomotopyResult; run = false) -> Dict{String,Any}
    to_dict(d::HomotopyDegree; run = false) -> Dict{String,Any}

The canonical form of a result: plain values (`Dict{String,Any}`, vectors, strings, numbers, `nothing`) that depend only on the input and the options, not on the machine, the
number of workers or the time of the run: per degree the `status` (`computed`, `over_budget` with `limit` `memory` or `time`, `interrupted`, `overflow`, `not_computed`,
`limitation`), the `group`, the `stage`, its homology and `stage_record`, the `coefficients` width and the verdicts of the identity checks. `canonical_json(to_dict(r))` is
byte-identical for equal values. With `run = true` the cost of the run is added (wall time, peak resident size and heap per degree, the budget, the configuration, the
provenance: Teocalli commit, Julia, machine), in the schema `teocalli-homotopy-run/1` of `homotopy_dict`.

**Method.** Serialisation of the typed result.
"""
function to_dict(d::HomotopyDegree; run::Bool = false, machine = nothing)
    e = Dict{String,Any}("status" => record_status(d), "route" => String(d.route),
                         "method" => "Whitehead tower, Teocalli.jl ($(d.route === :product ? "one stage per degree, product fibre" : "one stage per summand"))")
    run && (e["cost"] = Dict{String,Any}("wall_seconds" => d.seconds, "cumulative_seconds" => d.cumulative_seconds,
                                         "peak_rss_bytes" => d.peak_rss, "memory_measure" => memory_measure(), "peak_heap_bytes" => d.peak_heap, "peak_live_bytes" => d.peak_live, "machine" => machine))
    d.group === nothing || (e["group"] = group_dict(d.group))
    d.limit === nothing || (e["limit"] = String(d.limit))
    d.status === :limitation && (e["limitation"] = d.reason)
    d.status in (:not_computed, :interrupted, :overflow) && !isempty(d.reason) && (e["reason"] = d.reason)
    d.stage > 0 && (e["stage"] = d.stage; e["stage_homology"] = Any[group_dict(g) for g in d.stage_homology])
    e["checks"] = run ? deepcopy(d.checks) : canonical_checks(d.checks)
    d.status === :computed && (e["coefficients"] = String(d.coefficients))
    d.record === nothing || (e["stage_record"] = to_dict(d.record))
    return e
end

function to_dict(r::HomotopyResult; run::Bool = false)
    machine = get(r.provenance, "machine", Dict{String,Any}())
    degs = Dict{String,Any}(string(d.k) => to_dict(d; run, machine) for d in r.degrees)
    out = Dict{String,Any}("schema" => run ? "teocalli-homotopy-run/1" : "teocalli-homotopy/1", "name" => r.name, "facets_sha256" => r.facets_sha256,
                           "model" => r.model === nothing ? nothing : String(r.model), "pi1" => r.pi1, "model_counts" => r.counts, "n" => r.n,
                           "route" => String(r.route), "degrees" => degs)
    isempty(r.method) || (out["method"] = deepcopy(r.method))
    if run
        out["budget"] = Dict{String,Any}("seconds" => isfinite(r.budget.seconds) ? r.budget.seconds : nothing, "bytes" => r.budget.bytes)
        r.exec === nothing || (out["exec"] = to_dict(r.exec))
        out["provenance"] = r.provenance
        isempty(r.saved_data) || (out["saved_data"] = deepcopy(r.saved_data))
    end
    return out
end

"""
    homotopy_dict(r) -> Dict

`to_dict(r; run = true)`: the JSON form of a result with its cost and provenance, in the schema `teocalli-homotopy-run/1` that the cross-check harness reads.
"""
homotopy_dict(r::HomotopyResult) = to_dict(r; run = true)

"The canonical form of a stage record: plain values."
function to_dict(r::StageRecord)
    return Dict{String,Any}("k" => r.k, "stage" => r.stage, "route" => String(r.route), "cocycle_hash" => r.cocycle_hash,
                            "killed" => Any[Dict{String,Any}("stage" => x.stage, "n" => x.n, "moduli" => x.moduli, "group" => group_dict(x.group)) for x in r.killed],
                            "homology" => Any[group_dict(g) for g in r.homology])
end

function not_reached(k, route, reason; status = :not_computed, limit = nothing, seconds = 0.0, cumulative = 0.0, peak_live = 0, coefficients = :Int)
    return HomotopyDegree(k, status, nothing, limit, reason, seconds, cumulative, max(budget_peak_rss(), current_rss()), 0, peak_live, 0, AbelianGroup[], route, nothing, Dict{String,Any}(), nothing, coefficients)
end

"""
    stage_checks(stages, checked, N; limit = 10, sample = 0, seed = 0) -> Dict{String,Any}

The identity checks of a degree: `stage_identity_failures` on each stage in `stages` (the stages the degree uses that were built since the previous degree, and
the stage it computes on), in the degrees from the first one not yet checked on that stage (`checked[stage index]`, updated) to `N`. The result is
`{"verdict" => "pass" | "fail" | "not_run", "seconds", "stages" => [{"stage", "degrees" => [from, N], "failures"}], "reason"}` (the reason only for
`not_run`: the budget ran out during the checks; the degree's value is kept). With `sample = k > 0` the identities are tested on `k` right-bottom generators per degree and stage, drawn by
`Random.Xoshiro` from `seed`, the stage index and `N` (so a rerun draws the same generators); the result then has `"mode" => "sampled"`, `"sample"` and `"seed"`, else `"mode" => "all"`.

**Method.** The seven identities of a reduction on the generators the computation reaches, run on every stage of a production run.

**Reference.** Rubio and Sergeraert, Constructive algebraic topology, Bull. Sci. Math. 126 (2002) (reductions and the perturbation lemma).
"""
function stage_checks(stages::Vector{WhiteheadStage}, checked::Dict{Int,Int}, N::Integer; limit::Int = 10, sample::Integer = 0, seed::Integer = 0)
    t0 = time_ns()
    out = Dict{String,Any}("verdict" => "pass", "mode" => sample > 0 ? "sampled" : "all", "stages" => Any[])
    sample > 0 && (out["sample"] = Int(sample); out["seed"] = Int(seed))
    try
        for S in stages
            from = get(checked, S.index, -1) + 1
            from > N && continue
            rng = sample > 0 ? Random.Xoshiro(UInt64(seed) + 1_000_003 * UInt64(S.index) + UInt64(N)) : nothing
            failures = stage_identity_failures(S, N; limit, from, sample, rng)
            checked[S.index] = Int(N)
            push!(out["stages"], Dict{String,Any}("stage" => S.index, "degrees" => [from, Int(N)], "failures" => failures))
            isempty(failures) || (out["verdict"] = "fail")
        end
    catch e
        (e isa OverBudget || e isa Interrupted) || rethrow()
        out["verdict"] == "fail" || (out["verdict"] = "not_run")
        out["reason"] = e isa Interrupted ? "interrupted during the identity checks" : "the budget ran out during the identity checks: $(e.what)"
    end
    out["seconds"] = (time_ns() - t0) / 1e9
    return out
end

"""
    homotopy_groups(X, n; route = :product, budget = ResourceBudget(), top = top_dimension(X), effective_equivalence = nothing, on_degree = nothing, identities = :off) -> HomotopyResult

The homotopy groups ``\\pi_{k}(X)`` for ``k = 2, \\dots, n``, by the Whitehead tower. `X` is an effective simplicial set that is reduced (one vertex), simply connected and finite. The caller establishes simple connectivity: ``H_{1} = 0`` is checked, ``\\pi_{1} = 0`` is not.

For each ``k`` the run
1. kills the degree ``k - 1`` (when ``\\pi_{k-1} \\ne 0``),
2. checks that ``H_{i}`` of the stage is zero for ``i < k`` (Hurewicz), and
3. takes ``\\pi_{k} = H_{k}`` of the stage, with its representative cocycles. ``H_{k}`` is always computed.

**Keywords**
- `route` is `:product` (one stage per degree) or `:summand` (one stage per cyclic summand).
- `budget` is the budget of the run. When it is exhausted, the degree being computed is `:over_budget` (with `limit` `:time` or `:memory`) and the higher degrees are `:not_computed`.
- `on_degree(d)` is called with each finished `HomotopyDegree`.

**Limitations.** If `X` has nondegenerate 1-simplices, a `PerturbationSeriesError` from a stage is reported as a limitation (`:limitation`, with the stage in `reason`), not raised. On a 1-reduced `X` it propagates. Any other exception propagates.

**Checks.** `identities` is `:off`, `:sampled` or `:all`.
- With `:all`, every stage of the tower is checked by `stage_identity_failures` (the seven identities of both reductions, on the generators the computation reaches) in the degrees up to ``k + 1``, after degree ``k`` is computed.
- With `:sampled`, only `identity_sample` right-bottom generators (default 20) per degree and stage are checked, drawn from `identity_seed` (default 0). Seed and sample are recorded in the check.

The verdict is in `d.checks["stage_identities"]` (see `stage_checks`), and `identities_verdict(result)` summarises the run. The checks change no value. Their time is reported in the check, not in `seconds`, but it counts against the budget. `check_limit` is the most failures kept per stage. `check_stages = true` is a deprecated alias for `identities = :all`.
"""
function homotopy_groups(X::SimplicialSet, n::Integer; route::Symbol = :product, budget::Union{Nothing,ResourceBudget} = nothing, exec::Union{Nothing,ExecutionConfig} = nothing, effective_equivalence::Union{Nothing,Equivalence} = nothing,
                         top::Integer = effective_equivalence === nothing ? top_dimension(X) : 0, on_degree = nothing, name::AbstractString = X.name,
                         facets_sha256::Union{Nothing,AbstractString} = nothing, model::Union{Nothing,Symbol} = nothing,
                         pi1::AbstractString = "assumed", counts::AbstractVector{<:Integer} = Int[], identities::Symbol = :off, identity_sample::Integer = 20, identity_seed::Integer = 0,
                         check_stages::Bool = false, check_limit::Int = 10,
                         verbose::Bool = true, progress_io::IO = stderr, tower_homology::Symbol = :tower)
    n >= 2 || throw(ArgumentError("homotopy_groups: n = $n should be at least 2: pi_n is computed for n = 2, 3, ... (pi_1 is the fundamental group, decided by `Teocalli.Pi1.pi1_gate`)"))
    route in (:product, :summand) || throw(ArgumentError("homotopy_groups: route $route is not :product or :summand"))
    identities in (:off, :sampled, :all) || throw(ArgumentError("homotopy_groups: identities $(repr(identities)) is not :off, :sampled or :all"))
    if check_stages
        identities in (:off, :all) || throw(ArgumentError("homotopy_groups: check_stages = true (deprecated, the same as identities = :all) contradicts identities = $(repr(identities))"))
        identities = :all
    end
    identity_sample > 0 || throw(ArgumentError("homotopy_groups: identity_sample = $identity_sample should be positive"))
    tower_homology in (:tower, :full) || throw(ArgumentError("homotopy_groups: tower_homology $(repr(tower_homology)) is not :tower or :full"))
    cfg = exec === nothing ? default_execution() : exec                    # precedence: an explicit `budget`, then `exec`, then the session default
    scheduler_hint(cfg)
    run_exec = budget === nothing ? cfg : nothing
    budget === nothing && (budget = resource_budget(cfg))
    started = time_ns()
    progress = Progress(progress_io, verbose, started)
    degrees = HomotopyDegree[]
    bpl_ok = X.basis !== nothing && !isempty(X.basis(1))              # a base that is not 1-reduced: a series-bound error is a limitation
    S = nothing
    checked = Dict{Int,Int}()                  # stage index -> highest degree its identities were checked in (identities)
    pending = nothing                          # H_{k-1} of the stage, to be killed at the start of degree k
    stopped = nothing
    stopped_status = :not_computed             # the status of the degrees after a stop: :interrupted after an interruption
    elapsed() = (time_ns() - started) / 1e9
    width = Threads.Atomic{Int}(1)             # the widest width of the linear algebra used in the degree (index into COEFF_TYPES)
    _, saved_data = with_saved_em_data(cfg, Int(n) + 1) do          # K(pi, k) is used to degree n + 1 (saved K(pi, n) data: a no-op unless cfg.saved_em_data)
    with_execution(cfg) do
    with_budget(budget; started_ns = started) do
    Base.ScopedValues.with(ACTIVE_WIDTH => width) do
        for k in 2:Int(n)
            if stopped !== nothing
                d = not_reached(k, route, stopped; status = stopped_status)
                push!(degrees, d); on_degree === nothing || on_degree(d)
                continue
            end
            t0 = time_ns()
            width[] = 1
            reset_peak_live!()
            progress.printed = false
            progress_line!(progress, pending === nothing ? "computing pi_$k of $(name)" :
                                     "computing pi_$k of $(name): killing pi_$(k - 1) = $(pending.group) first (stage $(S === nothing ? 1 : S.index + 1))")
            status = :computed; limit = nothing; reason = ""
            H = nothing; hs = AbelianGroup[]
            prevS = S
            kill_hash = pending === nothing ? nothing : cocycle_hash(pending)       # the class that is killed at the start of this degree
            try
                if k == 2
                    S = whitehead_base(X; top, effective_equivalence)
                elseif pending !== nothing
                    S = kill_degree(S, k - 1; route, H = pending)
                    pending = nothing
                end
                for i in 1:k - 1
                    iszero_group(stage_homology(S, i)) ||
                        throw(ErrorException("homotopy_groups: H_$i of the stage $(S.index) before degree $k is $(stage_homology(S, i)), not zero"))
                end
                H = homology(S.effective_equivalence.right_complex, k)
                hs = AbelianGroup[stage_homology(S, i) for i in 1:k - 1]
                push!(hs, H.group)
                iszero_group(H.group) || (pending = H)
            catch e
                if e isa OverBudget
                    status = :over_budget; limit = e.limit; reason = e.what
                elseif e isa Interrupted || e isa InterruptException
                    status = :interrupted; reason = e isa Interrupted ? e.what : "interrupted by Ctrl-C"
                elseif e isa OverflowError
                    status = :overflow
                    reason = "integer overflow in degree $k: $(e.msg). The linear algebra widens its coefficients (Int128, then BigInt) by itself; this overflow is in the arithmetic of chain " *
                             "combinations and morphisms, or in a result that must fit Int (a representative, a cocycle value, an invariant factor)"
                elseif e isa PerturbationSeriesError && bpl_ok
                    status = :limitation
                    reason = "BPL series bound ($(e.maxiter)) at stage $(S === nothing ? 1 : S.index + 1) while computing degree $k (the kill of degree $(k - 1)); the base has " *
                             "$(X.basis === nothing ? 0 : length(X.basis(1))) nondegenerate 1-simplices, so it is not 1-reduced"
                else
                    rethrow()
                end
            end
            secs = (time_ns() - t0) / 1e9
            cum = elapsed()
            if status === :computed && cum > budget.seconds        # a run for this degree alone would have been stopped
                status = :over_budget; limit = :time; reason = "degree $k finished after $(round(cum; digits = 1)) s, over the budget of $(budget.seconds) s"
            end
            peak_live = budget_peak_live()
            if status === :computed
                checks = Dict{String,Any}()
                built = WhiteheadStage[]
                t = S
                while t !== nothing && t !== prevS             # the stages built for this degree (several on the summand route), oldest first
                    pushfirst!(built, t); t = t.prev
                end
                if identities !== :off
                    stages = copy(built)
                    S in stages || push!(stages, S)            # a stage reused from the previous degree: checked in the new degrees only
                    checks["stage_identities"] = stage_checks(stages, checked, k + 1; limit = check_limit, sample = identities === :sampled ? identity_sample : 0, seed = identity_seed)
                end
                # the record of the stage X<k>:what was killed to make it, the hash of the cocycles, its homology (H_1..H_k, or up to N + 1 with `tower_homology = :full`)
                full = copy(hs)
                if tower_homology === :full
                    try
                        for j in k + 1:Int(n) + 1
                            push!(full, stage_homology(S, j))
                        end
                    catch e
                        (e isa OverBudget || e isa Interrupted || e isa DegreeTruncationError) || rethrow()
                    end
                end
                killed = [(stage = t.index, n = t.kill.n, moduli = Int[t.kill.moduli...], group = moduli_group(t.kill.moduli)) for t in built if t.kill !== nothing]
                rec = StageRecord(k, S.index, route, killed, isempty(killed) ? nothing : kill_hash, full)
                GC.gc()
                progress.printed || progress_line!(progress, "pi_$k($(name)) = $(H.group)")
                d = HomotopyDegree(k, :computed, H.group, nothing, "", secs, cum, max(budget_peak_rss(), current_rss()), Int(Base.gc_live_bytes()), peak_live, S.index, hs, route, H, checks, rec, width_name(COEFF_TYPES[width[]]))
            else
                progress_line!(progress, "pi_$k($(name)) stopped: $(status === :over_budget ? "over budget ($limit)" : String(status)); $(first(reason, 160))"; force = progress.printed)
                d = not_reached(k, route, reason; status, limit, seconds = secs, cumulative = cum, peak_live, coefficients = width_name(COEFF_TYPES[width[]]))
                stopped = "not reached: degree $(k) is $(status === :limitation ? "a limitation" : status === :interrupted ? "interrupted" : status === :overflow ? "an overflow" : "over budget")"
                stopped_status = status === :interrupted ? :interrupted : :not_computed
                pending = nothing
            end
            push!(degrees, d)
            on_degree === nothing || on_degree(d)
        end
    end
    end
    end
    end
    cancel_requested() && clear_cancel!()          # a request is answered by the end of the run, seen or not
    return HomotopyResult(String(name), facets_sha256 === nothing ? nothing : String(facets_sha256), model, String(pi1), Int[counts...], Int(n), route, budget,
                          degrees, teocalli_provenance(), S, run_exec, saved_data)
end

"""
What to tell a person whose input is not simply connected: the gate's outcome with the abelianization of the fundamental group, and why the universal cover was not
taken (`why`, the cover's reason; the cover is taken whenever ``\\pi_{1}`` is finite and within the limits).
"""
function pi1_reason(gate::Pi1.GateResult, why::AbstractString = "")
    ab = join((string(c.abelianization) for c in gate.components if c.outcome !== :trivial), "; ")
    head = if gate.outcome === :nontrivial
        "pi_1 gate: the fundamental group is not trivial (its abelianization is $(isempty(ab) ? "unknown" : ab)), so the space is not simply connected and the Whitehead tower does not apply to it"
    else
        "pi_1 gate: could not decide whether the fundamental group is trivial (outcome $(gate.outcome)), so the Whitehead tower was not started; it needs a simply connected space"
    end
    return isempty(why) ? head : head * ". The universal cover was not taken: " * why
end

"""
    homotopy_groups(facets, n; model = :contractible, via = :cover, kw...) -> HomotopyResult

The same for the complex with the given maximal faces. The ``\\pi_{1}`` gate (`Pi1.pi1_gate`) runs first, and `facets_sha256` and `name` are recorded if given.

If ``\\pi_{1}`` is trivial, the tower runs on `input_model(facets, model)`. The default `model = :contractible` is reduced and has the fewest simplices. Its counts are recorded.

Otherwise (``\\pi_{1}`` nontrivial or undecided), the universal cover is taken (`universal_cover`).
- If ``\\pi_{1}`` is finite and the cover has at most `exec.cover_limit` simplices, the tower runs on the cover ``\\tilde{X}``, since ``\\pi_{k}(X) = \\pi_{k}(\\tilde{X})`` for ``k \\ge 2``. `r.method` records the cover (its order, certificates and the gate on it), and `show` says that the groups were reached through it.
- With `via = :wedge` and a complex of dimension at most 2, the tower runs instead on a wedge of ``r`` two-spheres, where ``r = |\\pi_{1}| \\, \\chi(X) - 1``. This wedge is homotopy equivalent to the cover: the cover is a simply connected 2-complex whose ``H_{2}`` is free of rank ``r`` (Hurewicz; Hatcher, Theorem 4.32 and Corollary 4.33). The theorem is recorded in `r.method`, and the rank of ``H_{2}`` of the cover is checked to be ``r``.
- If ``\\pi_{1}`` is infinite, needs more than `exec.coset_limit` live cosets in the enumeration, or has a cover over the limit, every degree is `:not_computed`, with the reason and the limit.

**Method.** ``\\pi_{k}(X) = \\pi_{k}(\\tilde{X})`` for ``k \\ge 2``, since a covering map is an isomorphism on ``\\pi_{k}`` for ``k \\ge 2``. The cover ``\\tilde{X}`` is `universal_cover`.

**Reference.** Hatcher, Algebraic Topology, Proposition 4.1.
"""
function homotopy_groups(facets::AbstractVector{<:AbstractVector{<:Integer}}, n::Integer; model::Symbol = :contractible, route::Symbol = :product, via::Symbol = :cover,
                         budget::Union{Nothing,ResourceBudget} = nothing, exec::Union{Nothing,ExecutionConfig} = nothing, on_degree = nothing, name::AbstractString = "",
                         facets_sha256::Union{Nothing,AbstractString} = nothing, kw...)
    n >= 2 || throw(ArgumentError("homotopy_groups: n = $n should be at least 2"))
    via in (:cover, :wedge) || throw(ArgumentError("homotopy_groups: via = $(repr(via)) is not :cover or :wedge"))
    top = maximum(length(f) for f in facets) - 1
    via === :wedge && top > 2 && throw(ArgumentError("homotopy_groups: via = :wedge is for complexes of dimension at most 2 (a simply connected 2-complex is a wedge of 2-spheres); this one has dimension $top"))
    gate = Pi1.pi1_gate(facets)
    fsha = facets_sha256 === nothing ? nothing : String(facets_sha256)
    if gate.outcome === :trivial && via === :cover
        X = input_model(facets, model; name)
        counts = nondegenerate_counts(X, top)
        return homotopy_groups(X, n; route, budget, exec, top, on_degree, name = isempty(name) ? X.name : name, facets_sha256, model, pi1 = String(gate.outcome), counts, kw...)
    end
    cfg = exec === nothing ? default_execution() : exec
    budget === nothing && (budget = resource_budget(cfg))
    function not_reached_result(reason, method)
        degs = HomotopyDegree[not_reached(k, route, reason) for k in 2:Int(n)]
        on_degree === nothing || foreach(on_degree, degs)
        return HomotopyResult(String(name), fsha, model, String(gate.outcome), Int[], Int(n), route, budget, degs, teocalli_provenance(), nothing, nothing, Dict{String,Any}[], method)
    end
    if length(gate.components) > 1
        why = "the complex has $(length(gate.components)) connected components; universal covers are taken for a connected complex"
        return not_reached_result(pi1_reason(gate, why), Dict{String,Any}("route" => "universal_cover", "cover_status" => "disconnected", "reason" => why))
    end
    U = universal_cover(facets; exec = cfg)
    cover = to_dict(U)
    if !(U.status in (:finite, :trivial))
        return not_reached_result(pi1_reason(gate, U.reason), Dict{String,Any}("route" => "universal_cover", "cover_status" => String(U.status), "reason" => U.reason, "cover" => cover))
    end
    if via === :wedge
        return homotopy_groups_wedge(U, cover, gate, n; model, route, budget, exec, on_degree, name, facets_sha256 = fsha, kw...)
    end
    size = U.order * simplex_count(U.facets)
    if size > cfg.cover_limit
        why = "the universal cover (|pi_1| = $(U.order)) has $size simplices, over exec.cover_limit = $(cfg.cover_limit); give `exec = ExecutionConfig(cover_limit = $(size))` or `via = :wedge` for a 2-complex"
        return not_reached_result(pi1_reason(gate, why), Dict{String,Any}("route" => "universal_cover", "cover_status" => "over_cover_limit", "reason" => why, "cover" => cover))
    end
    Xc = input_model(U.cover_facets, model; name)
    r = homotopy_groups(Xc, n; route, budget, exec, top, on_degree, name = isempty(name) ? Xc.name : name, facets_sha256 = fsha, model, pi1 = String(gate.outcome),
                        counts = nondegenerate_counts(Xc, top), kw...)
    return retag(r; method = Dict{String,Any}("route" => "universal_cover", "cover_status" => String(U.status), "cover" => cover))
end

# a copy of a result with some fields replaced
retag(r::HomotopyResult; kw...) = HomotopyResult((get(kw, f, getfield(r, f)) for f in fieldnames(HomotopyResult))...)

const WEDGE_THEOREM = "a simply connected 2-complex whose H_2 is free of rank r is homotopy equivalent to a wedge of r 2-spheres (Hurewicz, Hatcher Theorem 4.32, gives pi_2 = H_2 and a map of the wedge that is an isomorphism on homology; Hatcher Corollary 4.33 makes it a homotopy equivalence)"

# the tower on the wedge of r = |G| chi(X) - 1 two-spheres, for the cover U of a 2-complex
function homotopy_groups_wedge(U, cover, gate, n; model, route, budget, exec, on_degree, name, facets_sha256, kw...)
    N = U.order
    counts = face_counts(U.facets)
    chi = sum((-1)^(d - 1) * c for (d, c) in enumerate(counts))
    r = N * chi - 1
    H = space_homology(facet_space(U.cover_facets), 2)
    (iszero_group(H[2]) && H[3] == AbelianGroup(r, Int[])) ||
        error("homotopy_groups: the universal cover of order $N of the 2-complex has H_1 = $(H[2]) and H_2 = $(H[3]), not 0 and Z^$r with r = |pi_1| chi(X) - 1 = $r (a disagreement between two routes)")
    S2 = Space(sphere(2))
    W = r == 0 ? point_space() : wedge(fill(S2, r)...)
    res = homotopy_groups(W, n; route, budget, exec, on_degree, name = isempty(name) ? "wedge of $r 2-spheres" : name, kw...)
    return retag(res; name = String(name), facets_sha256, model, pi1 = String(gate.outcome),
                 method = Dict{String,Any}("route" => "wedge", "wedge_rank" => r, "theorem" => WEDGE_THEOREM, "cover_status" => String(U.status), "cover" => cover))
end


# ---- readable output -------------------------------------------------------------------------------------------------------------------------------------------------
"How to go on after a degree that stopped: what to give the computation, in terms of the configuration."
function stop_advice(r::HomotopyResult, d::HomotopyDegree)
    if d.status === :over_budget && d.limit === :memory
        lim = r.exec !== nothing ? r.exec.memory : r.budget.rss > 0 ? r.budget.rss : r.budget.bytes
        return "it ran out of memory (limit $(round(lim / 2^30; digits = 1)) GiB); give it more with `exec = ExecutionConfig(memory = $(ceil(Int, 2 * lim / 2^30))GiB)` on a machine that has it"
    elseif d.status === :over_budget && d.limit === :time
        return "it ran out of time; give it more with `exec = ExecutionConfig(seconds = $(isfinite(r.budget.seconds) ? ceil(Int, 4 * r.budget.seconds) : 86400))` or a later `deadline`"
    elseif d.status === :interrupted
        return "it was interrupted; the degrees before it are kept, call again to compute the rest"
    elseif d.status === :limitation
        return "the perturbation series did not end within its bound on this base"
    elseif d.status === :overflow
        return "an integer did not fit in 64 bits in the arithmetic of chain combinations (Teocalli keeps those in Int and reports an overflow instead of a wrong value); the space is beyond this version's `Int` combinations"
    end
    return ""
end

"""
    identities_verdict(r::HomotopyResult) -> NamedTuple

The verdict of the run-time identity checks of `r` (`homotopy_groups(...; identities)`): `(verdict, mode, degrees, failures)` where `verdict` is `:not_run` (checks off, or no
degree was checked), `:pass` or `:fail`; `mode` is `:off`, `:sampled` or `:all`; `degrees` lists the `k` whose check ran; `failures` is the number of failure messages kept. A pass
in the mode `:sampled` is a test on a subset of the generators.

**Method.** Summary of the per-degree `checks["stage_identities"]`.
"""
function identities_verdict(r::HomotopyResult)
    ran = Int[]; failures = 0; mode = :off; fail = false
    for d in r.degrees
        c = get(d.checks, "stage_identities", nothing)
        c === nothing && continue
        c["verdict"] == "not_run" && continue
        push!(ran, d.k)
        mode = c["mode"] == "sampled" ? (mode === :all ? :all : :sampled) : :all
        c["verdict"] == "fail" && (fail = true)
        for st in c["stages"]
            failures += length(st["failures"])
        end
    end
    return (verdict = isempty(ran) ? :not_run : fail ? :fail : :pass, mode = mode, degrees = ran, failures = failures)
end

function Base.show(io::IO, d::HomotopyDegree)
    print(io, "pi_", d.k, d.status === :computed ? " = $(d.group)" : " ($(d.status)$(d.limit === nothing ? "" : "/" * String(d.limit)))")
end

# what `r.method` says, for a person: on which space the tower ran
function method_lines(io::IO, r::HomotopyResult)
    isempty(r.method) && return
    c = get(r.method, "cover", nothing)
    order = c === nothing ? nothing : c["order"]
    if get(r.method, "route", "") == "wedge"
        println(io, "  via a wedge of ", r.method["wedge_rank"], " 2-spheres (pi_k of the universal cover of order ", order, " by the theorem: ", r.method["theorem"], ")")
    elseif order !== nothing
        println(io, "  via the universal cover (pi_1 of order ", order, "; the cover has ", sum(c["cover_simplices"]), " simplices, the complex ", sum(c["base_simplices"]), ")")
    else
        println(io, "  universal cover: ", get(r.method, "cover_status", "not taken"), isempty(get(r.method, "reason", "")) ? "" : " - " * first(r.method["reason"], 200))
    end
    return
end

function Base.show(io::IO, r::HomotopyResult)
    done = count(d -> d.status === :computed, r.degrees)
    print(io, "HomotopyResult(", r.name, ", pi_2..pi_", r.n, ": ", done, " of ", length(r.degrees), " computed)")
end

function Base.show(io::IO, ::MIME"text/plain", r::HomotopyResult)
    println(io, "Homotopy groups of ", isempty(r.name) ? "the space" : r.name, " (pi_1 ", r.pi1, "; ", r.route === :product ? "one stage per degree" : "one stage per summand", ")")
    method_lines(io, r)
    stop = nothing
    for d in r.degrees
        if d.status === :computed
            println(io, "  pi_", d.k, " = ", sprint(show, MIME"text/plain"(), d.group))
        else
            println(io, "  pi_", d.k, ": ", d.status === :over_budget ? "over budget ($(d.limit))" : d.status === :limitation ? "not computed (limitation)" : String(d.status), isempty(d.reason) ? "" : " - " * first(d.reason, 200))
            stop === nothing && (stop = d)
        end
    end
    if stop !== nothing
        adv = stop_advice(r, stop)
        isempty(adv) || println(io, "  Stopped at pi_", stop.k, ": ", adv, ".")
    end
    iv = identities_verdict(r)
    iv.verdict === :not_run || println(io, "  Identity checks (", iv.mode, "): ", iv.verdict === :pass ? "passed" : "FAILED ($(iv.failures) failures)", " for pi_", join(iv.degrees, ", pi_"), iv.mode === :sampled ? ", on a sample of the generators" : "")
    done = filter(d -> d.status === :computed, r.degrees)
    isempty(done) || print(io, "  (", round(last(done).cumulative_seconds; digits = 1), " s to pi_", last(done).k, ", Teocalli ", get(r.provenance, "teocalli_commit", "?"), ")")
end
