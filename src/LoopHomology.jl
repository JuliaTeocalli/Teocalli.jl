# SPDX-License-Identifier: GPL-3.0-or-later
# H_*(Omega X; Z) of a simply connected space, and the loop space as a `Space`, on the effective homology of Kan's loop group, whose right bottom is the cobar
# construction of the effective homology of X; the homology is that of the right bottom.
# Method: Adams' cobar construction, H_*(Omega X) = H_*(Cobar C(X)) for a 1-reduced X, made effective through the twisted product X x_tau GX (Kan's loop group) and the basic perturbation lemma;
# ref: Rubio and Sergeraert, "Constructive algebraic topology", Bull. Sci. Math. 126 (2002), Section 4; Adams, "On the cobar construction", PNAS 42 (1956).

"""
    LoopHomologyResult

`degrees[q + 1]` is the result for degree `q = 0..maxdeg` of ``H_{q}(\\Omega X;\\, \\mathbb{Z})``, `space` the name of X, `recipe` how X was built, `budget` and `exec` what the run was under, `provenance` the record of
`teocalli_provenance`. `homology_group(r, q)` is the group of a computed degree.
"""
struct LoopHomologyResult
    space::String
    recipe::Vector{Any}
    maxdeg::Int
    degrees::Vector{HomologyDegree}
    budget::ResourceBudget
    provenance::Dict{String,Any}
    exec::Union{Nothing,ExecutionConfig}
end

"``H_{q}`` of the result as a group (`nothing` if that degree was not computed)."
function homology_group(r::LoopHomologyResult, q::Integer)
    0 <= q <= r.maxdeg || throw(ArgumentError("homology_group: degree $q is not in 0:$(r.maxdeg)"))
    d = r.degrees[q + 1]
    return d.status === :computed ? d.group : nothing
end

# the refusals of a space whose loop space has no effective homology here (Kan's loop group needs one vertex, the cobar a chain complex without 1-cells); a locally effective set
# (a loop space, a construction) cannot be looked at, and the cobar refuses later if it is not 1-reduced
function check_loop_input(S::Space, who::AbstractString)
    X = S.set
    X.base_point === nothing && throw(ArgumentError("$who: $(S.name) has no base point"))
    if is_effective(X)
        nv = length(X.basis(0))
        nv == 1 || throw(ArgumentError("$who: $(S.name) has $nv vertices; the loop space is built for a simplicial set with one vertex (use `facet_space(...; model = :contractible)`)"))
        ne = X.maxdeg >= 1 ? length(X.basis(1)) : 0
        ne == 0 || throw(ArgumentError("$who: $(S.name) has $ne nondegenerate 1-simplices, so it is not 1-reduced: the cobar construction needs a simplicial set with one vertex and no 1-simplex"))
    end
    pi1_status(S) === :nontrivial && throw(ArgumentError("$who: $(S.name) is not simply connected (from its construction); its loop space is not connected and the cobar construction does not apply"))
    return nothing
end

"""
    loop_space_data(S::Space) -> (GX::SimplicialGroup, E::Equivalence)

Kan's loop group of `S` and the effective homology `C(GX) <= .. => Cobar(R)`, unevaluated: the maps are computed when used. `R` is the right bottom of the minimal reduction of the chain complex
when `S` is finite, else of `effective_homology(S)`.

For a finite space this uses the minimal reduction (`effective_homology(S; route = :minimal)`), because the top complex of a construction's equivalence (the bicone of a product's Eilenberg-Zilber, of a pushout) has generators in
  degrees 0 and 1 and its cobar is not defined, and because the minimal complex is the smallest.
"""
function loop_space_data(S::Space)
    check_loop_input(S, "loop_space")
    GX = loop_space(S.set; name = "Ω$(S.name)")
    E = loop_space_effective_homology(S.set, effective_homology(S; route = is_finite(S) ? :minimal : :auto); GX)
    return GX, E
end

"""
    loop_space(S::Space; n = 1, name) -> Space

The loop space ``\\Omega S`` as a `Space`: the set of Kan's loop group GS (locally effective, one vertex) with its effective homology (a cobar construction on the effective
homology of `S`), so that ``\\Omega`` ``\\Omega S``, `loop_homology` and `eilenberg_moore_pages` of a loop space go through the same calls. `S` must have one vertex and no 1-simplex. The ``\\pi_{1}`` status is that of
``\\pi_{1}(\\Omega S) = \\pi_{2}(S) = H_{2}(S)`` (Hurewicz, S simply connected), computed from the effective homology of `S` when it is asked for. `n` loops `n` times.

**Example**
```julia
julia> loop_homology(loop_space(sphere(3)), 4; verbose = false)     # Omega^2 S^3
```
"""
function loop_space(S::Space; n::Integer = 1, name::AbstractString = "Ω$(S.name)")
    n >= 1 || throw(ArgumentError("loop_space: n = $n < 1"))
    n > 1 && return loop_space(loop_space(S); n = n - 1)
    GX, E = loop_space_data(S)
    h2 = () -> begin
        g = homology_group(effective_homology(S).right_complex, 2)
        g.free_rank == 0 && isempty(g.torsion) ? :trivial : :nontrivial
    end
    return Space(GX.set; name, recipe = Any["loop", S.recipe], pi1 = h2, chains = E.left_complex, effective_equivalence = E, structural = true)
end

"""
    loop_homology(X, maxdeg; identities = :off, exec = nothing, budget = nothing, on_degree = nothing, verbose = true) -> LoopHomologyResult

``H_{q}(\\Omega X;\\, \\mathbb{Z})`` for q = 0..maxdeg, for a simply connected `X` with one vertex and no 1-simplex: a `Space` (`sphere`, `complex_projective_space(2)`, `suspension`, `×`, `loop_space(...)`, `facet_space(...)` of a
simply connected complex whose contractible model is 1-reduced) or a `SimplicialSet` (with `effective_equivalence`, its effective homology, if it is not finite). Without keywords: `loop_homology(complex_projective_space(2), 8)`.

The loop space is Kan's loop group GX, its effective homology the cobar construction of the effective homology of X, perturbed; the homology is that of the right bottom, degree by degree
(a stop keeps the degrees before it). `identities = :off | :sampled | :all` runs the seven identities of the reductions of the effective homology of GX on the degrees computed. `exec` is an
`ExecutionConfig` (memory, time, workers); a degree that does not fit is `:over_budget`, with the degrees before it kept. The result does not depend on the number of workers.

Refused (`ArgumentError`): more than one vertex, a nondegenerate 1-simplex, or a space that is not simply connected by its construction.

**Method.** ``H_{*}(\\Omega X) \\cong H_{*}(\\operatorname{Cobar} C(X))`` (Adams), with the effective homology of Rubio and Sergeraert.

**Reference.** Rubio and Sergeraert, Bull. Sci. Math. 126 (2002), Section 4.

**Example**
```julia
julia> loop_homology(sphere(3), 6)
H_*(Ω S^3; Z), degrees 0..6
  H_0 = Z
  H_1 = 0
  H_2 = Z
  H_3 = 0
  H_4 = Z
  H_5 = 0
  H_6 = Z
```

References: Adams, PNAS 42 (1956); Bott and Samelson, Comment. Math. Helv. 27 (1953); Milnor and Moore, Ann. of Math. 81 (1965); the tests check these theorems.
"""
function loop_homology(S::Space, maxdeg::Integer; identities::Symbol = :off, identity_sample::Integer = 20, identity_seed::Integer = 0,
                       exec::Union{Nothing,ExecutionConfig} = nothing, budget::Union{Nothing,ResourceBudget} = nothing, on_degree = nothing,
                       verbose::Bool = true, progress_io::IO = stderr)
    maxdeg >= 0 || throw(ArgumentError("loop_homology: maxdeg = $maxdeg should not be negative"))
    identities in (:off, :sampled, :all) || throw(ArgumentError("loop_homology: identities $(repr(identities)) is not :off, :sampled or :all"))
    identity_sample > 0 || throw(ArgumentError("loop_homology: identity_sample = $identity_sample should be positive"))
    check_loop_input(S, "loop_homology")
    cfg = exec === nothing ? default_execution() : exec
    scheduler_hint(cfg)
    run_exec = budget === nothing ? cfg : nothing
    budget === nothing && (budget = resource_budget(cfg))
    started = time_ns()
    progress = Progress(progress_io, verbose, started)
    E = nothing
    checked = Ref(-1)
    width = Threads.Atomic{Int}(1)
    group_of = (q, checks) -> begin
        E === nothing && (E = watch!(loop_space_data(S)[2]))          # kept for the census of a profile when WATCH_ENABLED (no cost otherwise)
        g = homology_group(E.right_complex, q)
        identity_checks!(checks, E, q, identities, identity_sample, identity_seed, checked)
        return g
    end
    degrees = HomologyDegree[]
    with_execution(cfg) do
    with_budget(budget; started_ns = started) do
    Base.ScopedValues.with(ACTIVE_WIDTH => width) do
        append!(degrees, homology_degree_loop(group_of, maxdeg, budget, started, progress, "Ω $(S.name)", on_degree, width))
    end
    end
    end
    cancel_requested() && clear_cancel!()
    return LoopHomologyResult(S.name, Any[S.recipe...], Int(maxdeg), degrees, budget, teocalli_provenance(), run_exec)
end

loop_homology(X::SimplicialSet, maxdeg::Integer; effective_equivalence::Union{Nothing,Equivalence} = nothing, name::AbstractString = X.name, kw...) =
    loop_homology(Space(X; name, effective_equivalence, recipe = Any["set", name], pi1 = effective_equivalence === nothing ? one_skeleton_pi1(X) : :unknown), maxdeg; kw...)

"""
    to_dict(r::LoopHomologyResult; run = false) -> Dict{String,Any}

The canonical form (schema `teocalli-loop-homology/1`; with `run = true`, `teocalli-loop-homology-run/1` with the cost, the budget, the configuration and the provenance): the space, its recipe,
`maxdeg` and per degree the `status` and `group`. It depends on the input and the options only; `canonical_json` of it is byte-identical for equal inputs.
"""
function to_dict(r::LoopHomologyResult; run::Bool = false)
    machine = get(r.provenance, "machine", Dict{String,Any}())
    out = Dict{String,Any}("schema" => run ? "teocalli-loop-homology-run/1" : "teocalli-loop-homology/1", "space" => r.space, "recipe" => deepcopy(r.recipe), "maxdeg" => r.maxdeg,
                           "degrees" => Dict{String,Any}(string(d.q) => to_dict(d; run, machine) for d in r.degrees))
    if run
        out["budget"] = Dict{String,Any}("seconds" => isfinite(r.budget.seconds) ? r.budget.seconds : nothing, "bytes" => r.budget.bytes)
        r.exec === nothing || (out["exec"] = to_dict(r.exec))
        out["provenance"] = r.provenance
    end
    return out
end

function Base.show(io::IO, r::LoopHomologyResult)
    done = count(d -> d.status === :computed, r.degrees)
    print(io, "LoopHomologyResult(Ω ", r.space, ", H_0..H_", r.maxdeg, ": ", done, " of ", length(r.degrees), " computed)")
end
function Base.show(io::IO, ::MIME"text/plain", r::LoopHomologyResult)
    println(io, "H_*(Ω ", r.space, "; Z), degrees 0..", r.maxdeg)
    show_homology_degrees(io, r.degrees, d -> homology_stop_advice(r.exec, r.budget, d))
    any(d -> d.status === :computed, r.degrees) && print(io, "  (Teocalli ", get(r.provenance, "teocalli_commit", "?"), ")")
end
