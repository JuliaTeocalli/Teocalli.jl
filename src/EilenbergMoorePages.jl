# SPDX-License-Identifier: GPL-3.0-or-later
# The pages of the Eilenberg-Moore spectral sequence of the loop space: E^r_{p,q}, the differentials d^r, E^infinity and the convergence level, on the effective complex of the loop space
# (a cobar construction) filtered by minus the length of the word.
# Method: the spectral sequence of the filtration of Cobar(R) by word length, E^2 = Cotor^{H_*(X)}(Z, Z) when H_*(X) is free, converging to H_*(Omega X); ref: Eilenberg and Moore, "Homology and fibrations I",
# Comment. Math. Helv. 40 (1966); McCleary, A User's Guide to Spectral Sequences, 2nd ed., Chapter 7.

"""
    EilenbergMoorePagesResult

The pages of the Eilenberg-Moore spectral sequence of ``\\Omega X`` for the space `space`, in the total degrees `0..maxdeg`.

- `pages[r]` holds the cells of ``E^{r}``, for `r = 1..length(pages)`; `einf` holds the cells of ``E^{\\infty}``.
- `homology[n + 1]` is the group ``H_{n}(\\Omega X)`` of the same complex (`nothing` if not computed).
- `convergence[n]` is the first `r` at which the page agrees with ``H_{n}`` (ranks and torsion orders).
- `converged` is the first page equal to ``E^{\\infty}`` in every computed cell (`nothing` if none of the pages computed is).
- `checks` holds the run-time checks. `assembly` checks that the ``E^{\\infty}`` of every total degree assembles to ``H_{n}``: free ranks add and torsion orders multiply.
- `stop` is the first stop of the run (`status`, `limit`, `reason`, and `at`: the cell, the degree or `"build"`), or `nothing` if the run went to the end.
"""
struct EilenbergMoorePagesResult
    space::String
    recipe::Vector{Any}
    maxdeg::Int
    rmax::Union{Int,Symbol}
    pages::Vector{Vector{SpectralCell}}
    einf::Vector{SpectralCell}
    homology::Vector{Union{Nothing,AbelianGroup}}
    convergence::Dict{Int,Int}
    converged::Union{Nothing,Int}
    checks::Dict{String,Any}
    stop::Union{Nothing,Dict{String,Any}}
    seconds::Float64
    peak_rss::Int
    budget::ResourceBudget
    provenance::Dict{String,Any}
    exec::Union{Nothing,ExecutionConfig}
end

"``E^{r}_{p,q}`` of the result (`r = 0` or `:infinity` for ``E^{\\infty}``); `nothing` if not computed."
function spectral_sequence_group(R::EilenbergMoorePagesResult, r, p::Integer, q::Integer)
    cells = (r === :infinity || r == 0) ? R.einf : (1 <= r <= length(R.pages) ? R.pages[r] : throw(ArgumentError("spectral_sequence_group: page $r was not computed (pages 1..$(length(R.pages)))")))
    i = findfirst(c -> c.p == p && c.q == q, cells)
    i === nothing && return (p + q < 0 || p + q > R.maxdeg) ? throw(ArgumentError("spectral_sequence_group: total degree $(p + q) is not in 0:$(R.maxdeg)")) : AbelianGroup(0, Int[])
    c = cells[i]
    return c.status === :computed ? c.group : nothing
end

# the cells of the total degrees 0..maxdeg: (p, n - p) for p from the lowest filtration index that can occur (a cobar word of length l has degree >= l) to the highest
function eilenberg_moore_cells(F::FilteredComplex, maxdeg::Integer)
    lo, hi = fl_range(F, maxdeg + 1)
    return [(p, n - p) for n in 0:Int(maxdeg) for p in max(lo, -n):hi]
end

"""
    eilenberg_moore_pages(X, maxdeg; rmax = :converge, exec = nothing, budget = nothing, verbose = true) -> EilenbergMoorePagesResult

The Eilenberg-Moore spectral sequence of the loop space of `X` in the total degrees `0..maxdeg`. It computes

- the pages ``E^{r}_{p,q}`` with ``p \\le 0``, where ``-p`` is the length of the cobar word and ``p + q`` the degree;
- the differentials ``d^{r}: E^{r}_{p,q} \\to E^{r}_{p-r,q+r-1}``: kernel, image, cokernel, and rank over ``\\mathbb{Q}``;
- ``E^{\\infty}``;
- the homology ``H_{n}(\\Omega X)`` of the same complex, and the convergence level of each degree.

`X` is a `Space` with one vertex and no 1-simplex (as for `loop_homology`), or a loop space `loop_space(S)`. As in `loop_homology`, a finite space uses its minimal reduction. ``E^{\\infty}`` is ``E^{r}`` above the length of the filtration.

`rmax = :converge` computes the pages until one equals ``E^{\\infty}`` in every cell. An integer `rmax` computes the pages `1..rmax`. A small example is `eilenberg_moore_pages(sphere(3), 6)`.

**Coefficients and stops.** The groups are computed on the integer lattices of the filtered complex in growing widths (`Int`, then `Int128`, then `BigInt`). A cell whose group does not fit in `Int` is `:overflow`, and the run goes on with the other cells. A budget stop or an interruption stops the run at that cell. The cells after it are `:not_computed`.

`to_dict(r)` is canonical.

**Method.** The filtration of the cobar construction by the length of the words.

**Reference.** Eilenberg and Moore, Comment. Math. Helv. 40 (1966); McCleary, A User's Guide to Spectral Sequences, Chapter 7.

**Example**
```julia
julia> eilenberg_moore_pages(sphere(3), 4)
Eilenberg-Moore spectral sequence of Ω S^3, total degrees 0..4: pages 1..1 (E^1 = E^infinity)
```
"""
function eilenberg_moore_pages(S::Space, maxdeg::Integer; rmax::Union{Integer,Symbol} = :converge, exec::Union{Nothing,ExecutionConfig} = nothing,
                               budget::Union{Nothing,ResourceBudget} = nothing, verbose::Bool = true, progress_io::IO = stderr)
    maxdeg >= 0 || throw(ArgumentError("eilenberg_moore_pages: maxdeg = $maxdeg should not be negative"))
    (rmax === :converge || (rmax isa Integer && rmax >= 1)) || throw(ArgumentError("eilenberg_moore_pages: rmax = $(repr(rmax)) should be :converge or a positive integer"))
    check_loop_input(S, "eilenberg_moore_pages")
    cfg = exec === nothing ? default_execution() : exec
    scheduler_hint(cfg)
    run_exec = budget === nothing ? cfg : nothing
    budget === nothing && (budget = resource_budget(cfg))
    started = time_ns()
    progress = Progress(progress_io, verbose, started)
    build = () -> begin
        _, E = loop_space_data(S)
        F = watch!(filtered_complex(E.right_complex, cobar_flin(E.right_complex); name = "em($(S.name))"))
        check_filtration(F, maxdeg + 1)
        F
    end
    run = compute_pages(build, F -> eilenberg_moore_cells(F, maxdeg), maxdeg, rmax, cfg, budget, started, progress; label = "Eilenberg-Moore spectral sequence of Ω $(S.name)")
    checks = Dict{String,Any}("assembly" => run.assembly)
    cancel_requested() && clear_cancel!()
    return EilenbergMoorePagesResult(S.name, Any[S.recipe...], Int(maxdeg), rmax isa Integer ? Int(rmax) : rmax, run.pages, run.einf, run.homology, run.convergence, run.converged, checks, run.stop,
                         (time_ns() - started) / 1e9, max(budget_peak_rss(), current_rss()), budget, teocalli_provenance(), run_exec)
end

eilenberg_moore_pages(X::SimplicialSet, maxdeg::Integer; effective_equivalence::Union{Nothing,Equivalence} = nothing, name::AbstractString = X.name, kw...) =
    eilenberg_moore_pages(Space(X; name, effective_equivalence, recipe = Any["set", name], pi1 = effective_equivalence === nothing ? one_skeleton_pi1(X) : :unknown), maxdeg; kw...)

"The status string of the run: `complete`, or the status of the first cell or degree that was not computed (`over_budget(memory)`, `interrupted`, `overflow`, `not_computed`)."
eilenberg_moore_outcome(r::EilenbergMoorePagesResult) = pages_outcome(r.stop, r.einf, r.pages, r.homology)

"""
    to_dict(r::EilenbergMoorePagesResult; run = false) -> Dict{String,Any}

The canonical form (schema `teocalli-eilenberg-moore-pages/1`; with `run = true`, `teocalli-eilenberg-moore-pages-run/1` with the cost, the budget, the configuration and the provenance): the space, `maxdeg`, `rmax`, the pages
(`pages["r"]["p,q"]`: status, group, the differential leaving the cell), `einf`, `homology`, `convergence`, `converged` and the checks. It depends on the input and the options only.
"""
function to_dict(r::EilenbergMoorePagesResult; run::Bool = false)
    out = Dict{String,Any}("schema" => run ? "teocalli-eilenberg-moore-pages-run/1" : "teocalli-eilenberg-moore-pages/1", "space" => r.space, "recipe" => deepcopy(r.recipe), "maxdeg" => r.maxdeg,
                           "rmax" => r.rmax isa Symbol ? String(r.rmax) : r.rmax,
                           "pages" => Dict{String,Any}(string(k) => cells_dict(pg) for (k, pg) in enumerate(r.pages)), "einf" => cells_dict(r.einf),
                           "homology" => Dict{String,Any}(string(n - 1) => group_dict(h) for (n, h) in enumerate(r.homology) if h !== nothing),
                           "convergence" => Dict{String,Any}(string(n) => v for (n, v) in r.convergence), "converged" => r.converged, "checks" => deepcopy(r.checks),
                           "stop" => deepcopy(r.stop))
    if run
        out["cost"] = Dict{String,Any}("wall_seconds" => r.seconds, "peak_rss_bytes" => r.peak_rss, "memory_measure" => memory_measure())
        out["budget"] = Dict{String,Any}("seconds" => isfinite(r.budget.seconds) ? r.budget.seconds : nothing, "bytes" => r.budget.bytes)
        r.exec === nothing || (out["exec"] = to_dict(r.exec))
        out["provenance"] = r.provenance
    end
    return out
end

function Base.show(io::IO, r::EilenbergMoorePagesResult)
    print(io, "EilenbergMoorePagesResult(Ω ", r.space, ", total degrees 0..", r.maxdeg, ", ", length(r.pages), " pages, ", eilenberg_moore_outcome(r), ")")
end

# one page as a table: a row per total degree n, a column per filtration p (0 printed as ·)
function show_eilenberg_moore_page(io::IO, cells::Vector{SpectralCell}, maxdeg::Integer)
    isempty(cells) && return
    ps = sort!(unique(c.p for c in cells))
    txt = cell_text
    w = max(6, maximum(length ∘ txt, cells))
    println(io, "    n \\ p ", join((lpad(string(p), w) for p in ps), " "))
    for n in 0:maxdeg
        row = Dict(c.p => txt(c) for c in cells if c.p + c.q == n)
        println(io, "    ", lpad(string(n), 5), "  ", join((lpad(get(row, p, ""), w) for p in ps), " "))
    end
end


function Base.show(io::IO, ::MIME"text/plain", r::EilenbergMoorePagesResult)
    conv = r.converged === nothing ? "" : " (E^$(r.converged) = E^infinity)"
    println(io, "Eilenberg-Moore spectral sequence of Ω ", r.space, ", total degrees 0..", r.maxdeg, ": pages 1..", length(r.pages), conv)
    for (k, pg) in enumerate(r.pages)
        println(io, "  E^", k, ":"); show_eilenberg_moore_page(io, pg, r.maxdeg)
        nz = nonzero_differentials(pg)
        isempty(nz) || println(io, "  d^", k, " nonzero from: ", join(nz, ", "))
    end
    println(io, "  E^infinity:"); show_eilenberg_moore_page(io, r.einf, r.maxdeg)
    hs = [h === nothing ? "?" : sprint(show, MIME"text/plain"(), h) for h in r.homology]
    println(io, "  H_n(Ω ", r.space, ") for n = 0..", r.maxdeg, ": ", join(hs, ", "))
    asm = get(r.checks, "assembly", Dict{String,Any}())
    isempty(asm) || println(io, "  E^infinity assembles to H_n: ", all(==("pass"), values(asm)) ? "yes" : "NO in degrees " * join(sort([k for (k, v) in asm if v != "pass"]), ", "), " (", length(asm), " degrees)")
    out = eilenberg_moore_outcome(r)
    out == "complete" || print(io, "  Stopped: ", out)
end
