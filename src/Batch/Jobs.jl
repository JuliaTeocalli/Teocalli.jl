# SPDX-License-Identifier: GPL-3.0-or-later
# Jobs: what a batch runs. A job is (input, invariant, keyword arguments); its id is a hash of that, of the Teocalli and Julia versions and of the Manifest, and of nothing
# about where or under which budget it runs.
# Method: content-addressed jobs; ref: none.

"What a job computes on: a facet file (`FacetInput`) or a constructor call from the fixed list `CONSTRUCTORS` (`ConstructorInput`)."
abstract type JobInput end

"""
    FacetInput(path; name = <file stem>)

A canonical facet file (one facet per line) with its SHA-256; the hash is checked again when the job runs, so a file that changed gives an error, not another result.
"""
struct FacetInput <: JobInput
    path::String
    sha256::String
    name::String
end
function FacetInput(path::AbstractString; name::AbstractString = first(splitext(basename(path))))
    p = abspath(path)
    isfile(p) || throw(ArgumentError("FacetInput: $p is not a file"))
    return FacetInput(p, Teocalli.facets_sha256(p), String(name))
end

"The constructors a `ConstructorInput` may name (`register_constructor!` adds one; a worker must register the same, see `LocalBackend(preload = ...)`)."
const CONSTRUCTORS = Dict{Symbol,Function}()
"Register `f(args::Int...)` (a function returning a simplicial set) as the constructor `name`."
register_constructor!(name::Symbol, f::Function) = (CONSTRUCTORS[name] = f; name)
register_constructor!(:sphere, Teocalli.sphere)
register_constructor!(:moore_space, (p, n) -> Teocalli.moore_space(p, n))
register_constructor!(:real_projective_bar_model, Teocalli.real_projective_bar_model)
register_constructor!(:sphere_wedge, Teocalli.sphere_wedge)
register_constructor!(:real_projective_space, n -> Teocalli.real_projective_space(n))
register_constructor!(:stunted_projective_space, (n, m) -> Teocalli.stunted_projective_space(n, m))
register_constructor!(:complex_projective_space, n -> Teocalli.complex_projective_space(n))
register_constructor!(:quaternionic_projective_space, n -> Teocalli.quaternionic_projective_space(n))
"The group `Z^r + Z/m_1 + ...` of a `em_homology` job: `ConstructorInput(:abelian_group, [r, m_1, ...])` (the orders after the free rank are the cyclic factors, each at least 2)."
abelian_group_input(r::Integer, ms::Integer...) = Teocalli.group_from_cyclic(r, collect(Int, ms))
register_constructor!(:abelian_group, abelian_group_input)

"""
    ConstructorInput(name, args)

A simplicial set built by the registered constructor `name` from integer arguments, for example `ConstructorInput(:moore_space, [5, 2])`.
"""
struct ConstructorInput <: JobInput
    name::Symbol
    args::Vector{Int}
    function ConstructorInput(name::Symbol, args::AbstractVector{<:Integer})
        haskey(CONSTRUCTORS, name) || throw(ArgumentError("ConstructorInput: $(repr(name)) is not a registered constructor; the constructors are $(join(sort!(collect(keys(CONSTRUCTORS))), ", "))"))
        return new(name, Int[args...])
    end
end
ConstructorInput(name::Symbol, args::Integer...) = ConstructorInput(name, Int[args...])

# ---- the invariants ------------------------------------------------------------------------------------------------------------------------------------------------
"What a run hands to an invariant: the configuration, `on_part(key, canonical, run)` for each finished part (a degree), and the machine record."
struct RunContext
    exec::ExecutionConfig
    on_part::Function
    machine::Any
end

"""
    InvariantSpec(; kwargs, run, ...)

One invariant a job may ask for. `kwargs` are the keyword arguments a job may give (`required` ones must be there; `symbols` are those whose value is a `Symbol`), `run(input, kw, ctx)` computes
and returns a result, `outcome(result)` is its status string (`"complete"`, `"over_budget(memory)"`, ...) and `to_dict(result)` its canonical form. Register with `register_invariant!`.
"""
Base.@kwdef struct InvariantSpec
    kwargs::Vector{Symbol}
    required::Vector{Symbol} = Symbol[]
    symbols::Vector{Symbol} = Symbol[]
    run::Function
    outcome::Function
    to_dict::Function = to_dict
    validate::Function = (input, kw) -> nothing
end

const INVARIANTS = Dict{Symbol,InvariantSpec}()
"Register an invariant under `name` (the package's invariants are registered below; a worker must register the same)."
register_invariant!(name::Symbol, spec::InvariantSpec) = (INVARIANTS[name] = spec; name)

"The input of a job as the object an invariant works on: the facets of a file (its hash checked), or the simplicial set a constructor builds."
function load_input(i::FacetInput)
    isfile(i.path) || error("the facet file $(i.path) of the job is not there")
    h = Teocalli.facets_sha256(i.path)
    h == i.sha256 || error("the facet file $(i.path) changed since the job was made: its SHA-256 is $h, the job has $(i.sha256)")
    return Teocalli.read_facets(i.path)
end
load_input(i::ConstructorInput) = Base.invokelatest(CONSTRUCTORS[i.name], i.args...)

"The status string of a `HomotopyResult`, a `EMHomologyResult` or a `LoopHomologyResult`: `complete`, or what stopped the first degree that was not computed: `over_budget(memory)`, `over_budget(time)`, `interrupted`, `limitation`, `overflow`, `not_computed`."
function homotopy_outcome(r::Union{Teocalli.HomotopyResult,Teocalli.EMHomologyResult,Teocalli.LoopHomologyResult})
    for d in r.degrees
        d.status === :computed && continue
        d.status === :over_budget && return string("over_budget(", d.limit, ")")
        return String(d.status)
    end
    return "complete"
end

function run_homotopy(input::JobInput, kw::NamedTuple, ctx::RunContext)
    data = load_input(input)
    on_degree = d -> d.status === :computed && ctx.on_part(string(d.k), to_dict(d), to_dict(d; run = true, machine = get(ctx.machine, "machine", nothing)))
    opts = Base.structdiff(kw, NamedTuple{(:n, :model)})
    if input isa FacetInput
        return Teocalli.homotopy_groups(data, kw.n; model = get(kw, :model, :contractible), name = input.name, facets_sha256 = input.sha256, exec = ctx.exec, on_degree, verbose = false, opts...)
    end
    return Teocalli.homotopy_groups(data, kw.n; exec = ctx.exec, on_degree, verbose = false, opts...)
end

register_invariant!(:homotopy_groups, InvariantSpec(;
    kwargs = [:n, :route, :model, :via, :identities, :tower_homology, :identity_sample, :identity_seed], required = [:n], symbols = [:route, :model, :via, :identities, :tower_homology],
    run = run_homotopy, outcome = homotopy_outcome,
    validate = function (input, kw)
        (haskey(kw, :model) && !(input isa FacetInput)) &&
            throw(ArgumentError("a job on a constructor has no `model` (the model is the input of facets); give it only with a FacetInput"))
        (haskey(kw, :via) && !(input isa FacetInput)) &&
            throw(ArgumentError("a job on a constructor has no `via` (universal covers are taken for facets); give it only with a FacetInput"))
        haskey(kw, :via) && !(kw.via in (:cover, :wedge)) && throw(ArgumentError("a homotopy_groups job has via = :cover or :wedge, not $(repr(kw.via))"))
        (input isa ConstructorInput && input.name === :abelian_group) &&
            throw(ArgumentError("a homotopy_groups job needs a space; the input :abelian_group is the group of a :em_homology job"))
    end))

# the universal cover of a facet complex:the order of pi_1 and the certificates, or why not; the limits are in the configuration of the memory class
function run_cover(input::JobInput, kw::NamedTuple, ctx::RunContext)
    return Teocalli.universal_cover(load_input(input); exec = ctx.exec)
end

# a cover that was determined (finite, trivial or infinite) is `complete`; one that stopped at a limit is a stop
cover_outcome(U) = U.status in (:finite, :trivial, :infinite) ? "complete" : U.status === :over_budget ? "over_budget(time)" : "not_computed"

register_invariant!(:universal_cover, InvariantSpec(;
    kwargs = Symbol[], run = run_cover, outcome = cover_outcome,
    validate = (input, kw) -> input isa FacetInput || throw(ArgumentError("a universal_cover job takes a FacetInput (the complex given by facets)"))))

function run_em_homology(input::JobInput, kw::NamedTuple, ctx::RunContext)
    pi = load_input(input)
    on_degree = d -> d.status === :computed && ctx.on_part(string(d.q), to_dict(d), to_dict(d; run = true, machine = get(ctx.machine, "machine", nothing)))
    return Teocalli.em_homology(pi, kw.n, kw.maxdeg; exec = ctx.exec, on_degree, verbose = false, Base.structdiff(kw, NamedTuple{(:n, :maxdeg)})...)
end

register_invariant!(:em_homology, InvariantSpec(;
    kwargs = [:n, :maxdeg, :factors, :identities, :identity_sample, :identity_seed], required = [:n, :maxdeg], symbols = [:factors, :identities],
    run = run_em_homology, outcome = homotopy_outcome,
    validate = (input, kw) -> (input isa ConstructorInput && input.name === :abelian_group) ||
                              throw(ArgumentError("a em_homology job takes the input ConstructorInput(:abelian_group, [r, m_1, ...]) (the group Z^r + Z/m_1 + ...)"))))

# the space of a job on a space: the facets of a file through `facet_space` (its model), or what a constructor builds (a `Space` or a simplicial set)
function load_space(input::JobInput, kw::NamedTuple)
    data = load_input(input)
    input isa FacetInput && return Teocalli.facet_space(data; model = get(kw, :model, :contractible), name = input.name, facets_sha256 = input.sha256)
    return Teocalli.Space(data)
end

function run_loop(input::JobInput, kw::NamedTuple, ctx::RunContext)
    S = load_space(input, kw)
    on_degree = d -> d.status === :computed && ctx.on_part(string(d.q), to_dict(d), to_dict(d; run = true, machine = get(ctx.machine, "machine", nothing)))
    return Teocalli.loop_homology(S, kw.maxdeg; exec = ctx.exec, on_degree, verbose = false, Base.structdiff(kw, NamedTuple{(:maxdeg, :model)})...)
end

register_invariant!(:loop_homology, InvariantSpec(;
    kwargs = [:maxdeg, :model, :identities, :identity_sample, :identity_seed], required = [:maxdeg], symbols = [:model, :identities],
    run = run_loop, outcome = homotopy_outcome,
    validate = function (input, kw)
        (haskey(kw, :model) && !(input isa FacetInput)) && throw(ArgumentError("a job on a constructor has no `model`; give it only with a FacetInput"))
        (input isa ConstructorInput && input.name === :abelian_group) && throw(ArgumentError("a loop_homology job needs a space; :abelian_group is the input of a :em_homology job"))
    end))

function run_em(input::JobInput, kw::NamedTuple, ctx::RunContext)
    S = load_space(input, kw)
    return Teocalli.eilenberg_moore_pages(S, kw.maxdeg; exec = ctx.exec, verbose = false, Base.structdiff(kw, NamedTuple{(:maxdeg, :model)})...)
end

register_invariant!(:eilenberg_moore_pages, InvariantSpec(;
    kwargs = [:maxdeg, :model, :rmax], required = [:maxdeg], symbols = [:model, :rmax],
    run = run_em, outcome = r -> Teocalli.eilenberg_moore_outcome(r),
    validate = function (input, kw)
        (haskey(kw, :model) && !(input isa FacetInput)) && throw(ArgumentError("a job on a constructor has no `model`; give it only with a FacetInput"))
        (input isa ConstructorInput && input.name === :abelian_group) && throw(ArgumentError("an eilenberg_moore_pages job needs a space; :abelian_group is the input of a :em_homology job"))
    end))

# the Serre pages:`fibration = :path_loop`, or `:tower` with `stage = k` (each stage of the tower is its own job)
function run_serre(input::JobInput, kw::NamedTuple, ctx::RunContext)
    S = load_space(input, kw)
    fib = kw.fibration === :path_loop ? Teocalli.path_loop_fibration(S) : Teocalli.tower_fibration(S, kw.stage)
    return Teocalli.serre_pages(fib, kw.maxdeg; exec = ctx.exec, verbose = false, Base.structdiff(kw, NamedTuple{(:maxdeg, :model, :fibration, :stage)})...)
end

register_invariant!(:serre_pages, InvariantSpec(;
    kwargs = [:maxdeg, :fibration, :stage, :model, :rmax], required = [:maxdeg, :fibration], symbols = [:fibration, :model, :rmax],
    run = run_serre, outcome = r -> Teocalli.serre_outcome(r),
    validate = function (input, kw)
        (haskey(kw, :model) && !(input isa FacetInput)) && throw(ArgumentError("a job on a constructor has no `model`; give it only with a FacetInput"))
        (input isa ConstructorInput && input.name === :abelian_group) && throw(ArgumentError("a serre_pages job needs a space; :abelian_group is the input of a :em_homology job"))
        kw.fibration in (:path_loop, :tower) || throw(ArgumentError("a serre_pages job has fibration = :path_loop or :tower, not $(repr(kw.fibration))"))
        if kw.fibration === :tower
            (haskey(kw, :stage) && kw.stage isa Integer && kw.stage >= 2) || throw(ArgumentError("a serre_pages job with fibration = :tower needs stage = k >= 2"))
        else
            haskey(kw, :stage) && throw(ArgumentError("a serre_pages job with fibration = :path_loop has no stage"))
        end
    end))

# ---- jobs --------------------------------------------------------------------------------------------------------------------------------------------------------------
"""
    Job(input, invariant = :homotopy_groups; kwargs...)

One computation: `Job(ConstructorInput(:sphere, 3), :homotopy_groups; n = 5)`, `Job(FacetInput("K3.txt"); n = 3, route = :product)`. The keyword arguments are checked against the invariant's list
(`INVARIANTS`) and the input's constructor against `CONSTRUCTORS`; anything else is an `ArgumentError`. The resources are not part of a job: they belong to the memory class it runs in.
"""
struct Job
    input::JobInput
    invariant::Symbol
    kwargs::NamedTuple
end
function Job(input::JobInput, invariant::Symbol = :homotopy_groups; kwargs...)
    spec = get(INVARIANTS, invariant, nothing)
    spec === nothing && throw(ArgumentError("Job: $(repr(invariant)) is not a registered invariant; the invariants are $(join(sort!(collect(keys(INVARIANTS))), ", "))"))
    bad = [k for (k, _) in kwargs if !(k in spec.kwargs)]
    isempty(bad) || throw(ArgumentError("Job: the invariant $invariant takes the keywords $(join(spec.kwargs, ", ")), not $(join(bad, ", "))"))
    miss = [k for k in spec.required if !haskey(kwargs, k)]
    isempty(miss) || throw(ArgumentError("Job: the invariant $invariant needs the keyword $(join(miss, ", "))"))
    kw = NamedTuple(k => (k in spec.symbols && v isa AbstractString ? Symbol(v) : v) for (k, v) in sort!(collect(kwargs); by = first))
    for (k, v) in pairs(kw)
        v isa Union{Integer,AbstractFloat,Bool,Symbol,AbstractString,Nothing} || throw(ArgumentError("Job: the value of $k is a $(typeof(v)); jobs take numbers, symbols and strings"))
    end
    spec.validate(input, kw)
    return Job(input, invariant, kw)
end

"A job on a constructor: `constructor_job(:moore_space, 5, 2; n = 4)`."
constructor_job(name::Symbol, args::Integer...; invariant::Symbol = :homotopy_groups, kwargs...) = Job(ConstructorInput(name, collect(Int, args)), invariant; kwargs...)
"A job on a facet file: `facet_job(\"my_triangulation.txt\"; n = 3)`."
facet_job(path::AbstractString; name::Union{Nothing,AbstractString} = nothing, invariant::Symbol = :homotopy_groups, kwargs...) =
    Job(name === nothing ? FacetInput(path) : FacetInput(path; name), invariant; kwargs...)

kwargs_dict(kw::NamedTuple) = Dict{String,Any}(String(k) => (v isa Symbol ? String(v) : v) for (k, v) in pairs(kw))

input_identity(i::FacetInput) = Dict{String,Any}("kind" => "facets", "name" => i.name, "sha256" => i.sha256)
input_identity(i::ConstructorInput) = Dict{String,Any}("kind" => "constructor", "name" => String(i.name), "args" => copy(i.args))
input_dict(i::FacetInput) = merge(input_identity(i), Dict{String,Any}("path" => i.path))
input_dict(i::ConstructorInput) = input_identity(i)

"""
    job_dict(job) -> Dict{String,Any}

The job as plain values (what a worker receives and what a result file records): the input (with the path of a facet file), the invariant and the keywords.
"""
job_dict(j::Job) = Dict{String,Any}("input" => input_dict(j.input), "invariant" => String(j.invariant), "kwargs" => kwargs_dict(j.kwargs))

"The job that `job_dict` describes."
function job_from_dict(d::AbstractDict)
    i = d["input"]
    input = i["kind"] == "facets" ? FacetInput(String(i["path"]), String(i["sha256"]), String(i["name"])) : ConstructorInput(Symbol(i["name"]), Int[i["args"]...])
    return Job(input, Symbol(d["invariant"]); (Symbol(k) => v for (k, v) in d["kwargs"])...)
end

const MANIFEST_HASH = Ref{Union{Nothing,Tuple{String,String}}}(nothing)
"The SHA-256 of the Manifest.toml of the active project (`\"none\"` if there is none): part of every job id, so that a changed dependency is another job."
function manifest_hash()
    proj = Base.active_project()
    proj === nothing && return "none"
    cached = MANIFEST_HASH[]
    cached !== nothing && cached[1] == proj && return cached[2]
    m = Base.project_file_manifest_path(proj)
    h = m === nothing || !isfile(m) ? "none" : bytes2hex(open(SHA.sha256, m))
    MANIFEST_HASH[] = (proj, h)
    return h
end

"The part of an id that is not the job: `{teocalli, julia, manifest}`."
environment_identity() = Dict{String,Any}("teocalli" => string(pkgversion(Teocalli)), "julia" => string(VERSION), "manifest" => manifest_hash())

"""
    job_id(job; environment = environment_identity()) -> String

The hash (SHA-256, hex) of `canonical_json` of the job's identity (its input without the path of a file, its invariant, its sorted keywords) and of the Teocalli version, the Julia version and
the Manifest hash. It does not depend on the budget, the backend, the worker count or the place of the facet file.
"""
function job_id(j::Job; environment::AbstractDict = environment_identity())
    d = Dict{String,Any}("input" => input_identity(j.input), "invariant" => String(j.invariant), "kwargs" => kwargs_dict(j.kwargs), "environment" => Dict{String,Any}(String(k) => v for (k, v) in environment))
    return bytes2hex(SHA.sha256(canonical_json(d)))
end

Base.show(io::IO, j::Job) = print(io, "Job(", j.input isa FacetInput ? j.input.name : string(j.input.name, "(", join(j.input.args, ", "), ")"), ", :", j.invariant,
                                  isempty(j.kwargs) ? "" : "; " * join(("$k = $(repr(v))" for (k, v) in pairs(j.kwargs)), ", "), ")")
