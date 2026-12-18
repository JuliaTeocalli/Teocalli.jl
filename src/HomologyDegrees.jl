# SPDX-License-Identifier: GPL-3.0-or-later
# The per-degree records and the degree loop shared by the invariants that are the homology of an effective complex, degree by degree: `em_homology` and `loop_homology`.
# Method: H_q of the right bottom of an effective homology, one degree at a time under the budget of the run, so that a stop keeps the degrees before it; ref: none.

"""
    HomologyDegree

The result for one degree `q` of a homology invariant (`em_homology`, `loop_homology`): `status` (`:computed`, `:over_budget` with `limit` `:memory` or `:time`, `:interrupted`, `:overflow`, `:not_computed` for a
degree after a stop), the `group` when computed, `reason` for a stop, the `seconds` of this degree (the first one includes building the effective homology), `peak_rss` (memory of the process by `memory_measure()`) and
`peak_live` (live heap), `coefficients` (the width the linear algebra needed) and `checks` (the identity checks of the effective homology that ran, `identities`). `EMHomologyDegree` is the same type.
"""
struct HomologyDegree
    q::Int
    status::Symbol
    group::Union{Nothing,AbelianGroup}
    limit::Union{Nothing,Symbol}
    reason::String
    seconds::Float64
    peak_rss::Int
    peak_live::Int
    coefficients::Symbol
    checks::Dict{String,Any}
end

"The record of one degree of `em_homology` (another name of the type `HomologyDegree`)."
const EMHomologyDegree = HomologyDegree

homology_not_reached(q, reason; status = :not_computed, limit = nothing, seconds = 0.0, peak_live = 0, coefficients = :Int) =
    HomologyDegree(q, status, nothing, limit, reason, seconds, max(budget_peak_rss(), current_rss()), peak_live, coefficients, Dict{String,Any}())

"""
    identity_checks!(checks, E, q, identities, sample, seed, checked::Ref{Int})

The seven identities of the reductions of the equivalence `E` in the degrees `checked[] + 1 .. q + 1` (``H_{q}`` needs the differentials of degrees `q` and `q + 1`), recorded as `checks["effective_homology_identities"]`;
`identities` is `:sampled` (`sample` generators per degree, drawn from `Xoshiro(seed + 1_000_003 + q + 1)`) or `:all`. A budget stop or an interruption inside the checks gives the verdict `not_run`, not a stop of the degree.
"""
function identity_checks!(checks::Dict{String,Any}, E, q::Integer, identities::Symbol, identity_sample::Integer, identity_seed::Integer, checked::Base.RefValue{Int})
    identities === :off && return checks
    N = q + 1
    from = checked[] + 1
    from <= N || return checks
    rng = identities === :sampled ? Random.Xoshiro(UInt64(identity_seed) + 1_000_003 + UInt64(N)) : nothing
    c = Dict{String,Any}("mode" => identities === :sampled ? "sampled" : "all", "degrees" => [from, N])
    identities === :sampled && (c["sample"] = Int(identity_sample); c["seed"] = Int(identity_seed))
    try
        fails = effective_homology_identity_failures(E, N; from, sample = identities === :sampled ? Int(identity_sample) : 0, rng)
        c["failures"] = fails; c["verdict"] = isempty(fails) ? "pass" : "fail"
        checked[] = N
    catch e
        (e isa OverBudget || e isa Interrupted) || rethrow()
        c["verdict"] = "not_run"; c["failures"] = String[]
        c["reason"] = e isa Interrupted ? "interrupted during the identity checks" : "the budget ran out during the identity checks: $(e.what)"
    end
    checks["effective_homology_identities"] = c
    return checks
end

"""
    homology_degree_loop(group_of, maxdeg, budget, started, progress, name, on_degree, width) -> Vector{HomologyDegree}

Degrees `0..maxdeg` of a homology invariant: `group_of(q, checks)` returns ``H_{q}`` (and may fill `checks`); a budget stop (`OverBudget`), an interruption, or an `OverflowError` outside the linear algebra stops
the run at that degree with its status, and the degrees after it are `:not_computed` (`:interrupted` after an interruption). Must run inside `with_budget(budget)` and with `ACTIVE_WIDTH => width`. Progress lines
say "computing ``H_{q}`` of `name`" and "``H_{q}``(`name`) = ...". `on_degree(d)` is called with every record.
"""
function homology_degree_loop(group_of, maxdeg::Integer, budget::ResourceBudget, started::UInt64, progress::Progress, name::AbstractString, on_degree, width::Threads.Atomic{Int})
    degrees = HomologyDegree[]
    stopped = nothing; stopped_status = :not_computed
    for q in 0:Int(maxdeg)
        if stopped !== nothing
            d = homology_not_reached(q, stopped; status = stopped_status)
            push!(degrees, d); on_degree === nothing || on_degree(d)
            continue
        end
        t0 = time_ns()
        width[] = 1
        reset_peak_live!()
        progress.printed = false
        progress_line!(progress, "computing H_$q of $name")
        status = :computed; limit = nothing; reason = ""
        group = nothing; checks = Dict{String,Any}()
        try
            group = group_of(q, checks)
        catch e
            if e isa OverBudget
                status = :over_budget; limit = e.limit; reason = e.what
            elseif e isa Interrupted || e isa InterruptException
                status = :interrupted; reason = e isa Interrupted ? e.what : "interrupted by Ctrl-C"
            elseif e isa OverflowError
                status = :overflow
                reason = "integer overflow in degree $q: $(e.msg). The linear algebra widens its coefficients by itself; this overflow is in the arithmetic of chain combinations and morphisms"
            else
                rethrow()
            end
        end
        secs = (time_ns() - t0) / 1e9
        if status === :computed && (time_ns() - started) / 1e9 > budget.seconds
            status = :over_budget; limit = :time; reason = "degree $q finished after $(round((time_ns() - started) / 1e9; digits = 1)) s, over the budget of $(budget.seconds) s"
        end
        peak_live = budget_peak_live()
        if status === :computed
            progress.printed || progress_line!(progress, "H_$q($name) = $(sprint(show, MIME"text/plain"(), group))")
            d = HomologyDegree(q, :computed, group, nothing, "", secs, max(budget_peak_rss(), current_rss()), peak_live, width_name(COEFF_TYPES[width[]]), checks)
        else
            progress_line!(progress, "H_$q($name) stopped: $(status === :over_budget ? "over budget ($limit)" : String(status)); $(first(reason, 160))"; force = progress.printed)
            d = homology_not_reached(q, reason; status, limit, seconds = secs, peak_live, coefficients = width_name(COEFF_TYPES[width[]]))
            stopped = "not reached: degree $q is $(status === :interrupted ? "interrupted" : status === :overflow ? "an overflow" : "over budget")"
            stopped_status = status === :interrupted ? :interrupted : :not_computed
        end
        push!(degrees, d)
        on_degree === nothing || on_degree(d)
    end
    return degrees
end

"""
    to_dict(d::HomologyDegree; run = false) -> Dict{String,Any}

The canonical form of one degree: `status`, `group`, `limit`, `reason` (for a stop), `checks` (without timings), `coefficients`; with `run = true` also the cost.
"""
function to_dict(d::HomologyDegree; run::Bool = false, machine = nothing)
    e = Dict{String,Any}("status" => String(d.status))
    run && (e["cost"] = Dict{String,Any}("wall_seconds" => d.seconds, "peak_rss_bytes" => d.peak_rss, "memory_measure" => memory_measure(), "peak_live_bytes" => d.peak_live, "machine" => machine))
    d.group === nothing || (e["group"] = group_dict(d.group))
    d.limit === nothing || (e["limit"] = String(d.limit))
    d.status in (:not_computed, :interrupted, :overflow) && !isempty(d.reason) && (e["reason"] = d.reason)
    e["checks"] = run ? deepcopy(d.checks) : canonical_checks(d.checks)
    d.status === :computed && (e["coefficients"] = String(d.coefficients))
    return e
end

Base.show(io::IO, d::HomologyDegree) = print(io, "H_", d.q, d.status === :computed ? " = $(d.group)" : " ($(d.status)$(d.limit === nothing ? "" : "/" * String(d.limit)))")

# the advice after the first stopped degree of a homology invariant run under `budget` and `exec`
function homology_stop_advice(exec, budget::ResourceBudget, d::HomologyDegree)
    if d.status === :over_budget && d.limit === :memory
        lim = exec !== nothing ? exec.memory : budget.rss > 0 ? budget.rss : budget.bytes
        return "it ran out of memory (limit $(round(lim / 2^30; digits = 1)) GiB); give it more with `exec = ExecutionConfig(memory = $(ceil(Int, 2 * lim / 2^30))GiB)` on a machine that has it"
    elseif d.status === :over_budget && d.limit === :time
        return "it ran out of time; give it more with `exec = ExecutionConfig(seconds = $(isfinite(budget.seconds) ? ceil(Int, 4 * budget.seconds) : 86400))` or a later `deadline`"
    elseif d.status === :interrupted
        return "it was interrupted; the degrees before it are kept, call again to compute the rest"
    elseif d.status === :overflow
        return "an integer did not fit in 64 bits in the arithmetic of chain combinations (Teocalli reports an overflow instead of a wrong value)"
    end
    return ""
end

# the lines of a text/plain show of the degrees: groups, the first stop with its advice, the identity verdict
function show_homology_degrees(io::IO, degrees::Vector{HomologyDegree}, advice)
    stop = nothing
    for d in degrees
        if d.status === :computed
            println(io, "  H_", d.q, " = ", sprint(show, MIME"text/plain"(), d.group))
        else
            println(io, "  H_", d.q, ": ", d.status === :over_budget ? "over budget ($(d.limit))" : String(d.status), isempty(d.reason) ? "" : " - " * first(d.reason, 200))
            stop === nothing && (stop = d)
        end
    end
    if stop !== nothing
        adv = advice(stop)
        isempty(adv) || println(io, "  Stopped at H_", stop.q, ": ", adv, ".")
    end
    verdicts = filter(!isnothing, [get(d.checks, "effective_homology_identities", nothing) for d in degrees])
    if !isempty(verdicts)
        ran = filter(c -> c["verdict"] != "not_run", verdicts)
        isempty(ran) || println(io, "  Identity checks (", ran[1]["mode"], "): ", all(c -> c["verdict"] == "pass", ran) ? "passed" : "FAILED", ran[1]["mode"] == "sampled" ? ", on a sample of the generators" : "")
    end
end
