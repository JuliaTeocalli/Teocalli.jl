# SPDX-License-Identifier: GPL-3.0-or-later
# The pages of the Serre spectral sequence of a fibration F -> E -> B: the path-loop fibration Omega X -> PX -> X and the stages K(pi_k, k - 1) -> X<k+1> -> X<k> of the Whitehead tower.
# The effective complex of the total space is the tensor product of the base's and the fibre's, perturbed (`fibration_total_effective_homology`), filtered by the degree of the base factor
# (`tensor_product_flin`); the pages are computed by the shared run of src/SpectralPages.jl.
# Method: the Serre spectral sequence of a fibration with simply connected base, E^2_{p,q} = H_p(B; H_q(F)) => H_{p+q}(E), from the filtration of the twisted tensor product by the degree of the base;
# ref: Serre, "Homologie singuliere des espaces fibres", Ann. of Math. 54 (1951); McCleary, A User's Guide to Spectral Sequences, 2nd ed., Chapter 5.
#
# (1) The total space of the path-loop fibration (`loop_fibration`, the twisted product X x_tau GX) gets an effective homology as a fibration with an effective fibre: the minimal reduction
# of C(X) tensored with the cobar equivalence of the loop group, perturbed by the basic perturbation lemma. (2) A tower stage kills all of pi_k at once (the `:product` route of
# `homotopy_groups`, one fibre K(pi_k, k - 1) for the whole group); for a cyclic pi_k this is the fibration that kills one summand. (3) E^r is computed for r >= 1, E^infinity is E^r
# above the length of the filtration.

"""
    SerreFibration

A fibration ``F \\to E \\to B`` whose Serre pages `serre_pages` computes: `kind` is `:path_loop` (``\\Omega X \\to PX \\to X``, `path_loop_fibration`) or `:tower` (the stage ``K(\\pi_{k}, k - 1) \\to X\\langle k+1\\rangle \\to X\\langle k\\rangle`` of the
Whitehead tower, `tower_fibration`), `space` the space X and `k` the stage (0 for `:path_loop`). Nothing is built until `serre_pages` runs, inside its budget.
"""
struct SerreFibration
    kind::Symbol
    space::Space
    k::Int
end

"""
    path_loop_fibration(X) -> SerreFibration

The path-loop fibration ``\\Omega X \\to PX \\to X`` of the simply connected space `X` (a `Space` with one vertex and no 1-simplex, or a loop space, as for `loop_homology`), in Kan's model: the twisted product
``X \\times_\\tau GX`` of `X` with its loop group, whose total space is contractible.

The total space gets the effective homology of `fibration_total_effective_homology` (see the header of src/SerrePages.jl).

**Method.** Kan's loop group fibration.

**Reference.** May, Simplicial Objects in Algebraic Topology, Sections 26-27.
"""
function path_loop_fibration(S::Space)
    check_loop_input(S, "path_loop_fibration")
    return SerreFibration(:path_loop, S, 0)
end
path_loop_fibration(X::SimplicialSet; name::AbstractString = X.name) = path_loop_fibration(Space(X; name))

"""
    tower_fibration(X, k) -> SerreFibration

The fibration ``K(\\pi_{k}, k - 1) \\to X\\langle k+1\\rangle \\to X\\langle k\\rangle`` of the Whitehead tower of the simply connected space `X` (``k \\ge 2``, ``X\\langle 2\\rangle = X``): the stage ``X\\langle k\\rangle`` is built as `homotopy_groups` builds it (the minimal
reduction of a finite space, the effective homology of a construction; one kill per degree 2..k-1, the whole group at once), ``\\pi_{k} = H_{k}(X\\langle k\\rangle)`` is computed by the tower (Hurewicz), and ``X\\langle k+1\\rangle`` is its kill.
If ``\\pi_{k}`` is zero there is no fibration at stage k, and `serre_pages` throws an `ArgumentError`.

All of ``\\pi_{k}`` is killed by one fibration, as `kill_degree(; route = :product)` does.
"""
function tower_fibration(S::Space, k::Integer)
    k >= 2 || throw(ArgumentError("tower_fibration: k = $k should be at least 2 (the stage X<k> with pi_k its first homotopy group)"))
    pi1_status(S) === :nontrivial && throw(ArgumentError("tower_fibration: the fundamental group of $(S.name) is not trivial (known from its construction), so the Whitehead tower does not apply"))
    return SerreFibration(:tower, S, Int(k))
end
tower_fibration(X::SimplicialSet, k::Integer; name::AbstractString = X.name) = tower_fibration(Space(X; name), k)

fibration_base(f::SerreFibration) = f.kind === :path_loop ? f.space.name : f.k == 2 ? f.space.name : "$(f.space.name)⟨$(f.k)⟩"
fibration_total_name(f::SerreFibration) = f.kind === :path_loop ? "P$(f.space.name)" : "$(f.space.name)⟨$(f.k + 1)⟩"
fibration_fibre(f::SerreFibration, pik) = f.kind === :path_loop ? "Ω$(f.space.name)" : pik === nothing ? "K(π_$(f.k),$(f.k - 1))" : "K($(sprint(show, pik)),$(f.k - 1))"

# the stage X<k> of the tower, as homotopy_groups builds it (see `tower_fibration`)
function tower_base(f::SerreFibration)
    S = f.space
    B = whitehead_base(S.set; effective_equivalence = is_finite(S) ? nothing : effective_homology(S))
    for j in 2:f.k - 1
        B = kill_degree(B, j)
    end
    return B
end

# the effective homology of the total space: (Equivalence, pi_k or nothing)
function serre_total_effective_homology(f::SerreFibration)
    S = f.space
    if f.kind === :path_loop
        X = S.set
        EB = effective_homology(S; route = is_finite(S) ? :minimal : :auto)
        GX = loop_space(X; name = "Ω$(S.name)")
        EG = loop_space_effective_homology(X, EB; GX)
        pc = product_complexes(X, GX.set; CX = EB.left_complex, CY = EG.left_complex, effective = false)
        return fibration_total_effective_homology(loop_fibration(X, GX), pc, EB, EG), nothing
    end
    B = tower_base(f)
    H = homology(B.effective_equivalence.right_complex, f.k)
    isempty(H.moduli) && throw(ArgumentError("tower_fibration: pi_$(f.k)($(S.name)) = H_$(f.k)($(fibration_base(f))) is zero, so the tower has no fibration at stage $(f.k)"))
    T = kill_group(B, f.k; H)
    return T.effective_equivalence, H.group
end

"""
    SerrePagesResult

The Serre pages of a `SerreFibration` in the total degrees `0..maxdeg`: `pages[r]` the cells ``E^{r}_{p,q}`` (``p, q \\ge 0``, ``p + q \\le`` `maxdeg`) of the pages `r = 1..length(pages)`, `einf` those of ``E^{\\infty}``,
`homology[n + 1]` the group ``H_{n}`` of the total space (of the same complex), `convergence[n]` the first `r` at which the page agrees with ``H_{n}``, `converged` the first page equal to ``E^{\\infty}`` in every cell,
``\\pi_{k}`` the group ``\\pi_{k}`` of a tower stage (computed; `nothing` for the path-loop fibration or before it is built), `checks` the run-time checks, `stop` the first stop of the run.

Checks: `assembly[n]` (``E^{\\infty}`` of total degree ``n`` assembles to ``H_{n}``: free ranks add, torsion orders multiply); `bookkeeping[r]` (each ``E^{r+1}_{p,q}`` with ``p + q <`` `maxdeg` has the free rank of ``E^{r}`` minus the
ranks of the ``d^{r}`` leaving and entering it, and when the groups are finite the order ``|\\ker d^{r}_{\\mathrm{out}}| / |\\operatorname{im} d^{r}_{\\mathrm{in}}|``; the page after the last is ``E^{\\infty}`` when the run converged); `path_loop` for the
path-loop fibration (``E^{\\infty}`` is ``\\mathbb{Z}`` at ``(0, 0)`` and zero elsewhere, ``H_{n} = 0`` for ``n > 0``). Each is `"pass"` or `"fail"`, absent where a cell was not computed.
"""
struct SerrePagesResult
    fibration::SerreFibration
    pi_k::Union{Nothing,AbelianGroup}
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

"``E^{r}_{p,q}`` of the result (`r = 0` or `:infinity` for ``E^{\\infty}``); `nothing` if not computed; zero outside the first quadrant."
function spectral_sequence_group(R::SerrePagesResult, r, p::Integer, q::Integer)
    cells = (r === :infinity || r == 0) ? R.einf : (1 <= r <= length(R.pages) ? R.pages[r] : throw(ArgumentError("spectral_sequence_group: page $r was not computed (pages 1..$(length(R.pages)))")))
    (p + q < 0 || p + q > R.maxdeg) && throw(ArgumentError("spectral_sequence_group: total degree $(p + q) is not in 0:$(R.maxdeg)"))
    i = findfirst(c -> c.p == p && c.q == q, cells)
    i === nothing && return AbelianGroup(0, Int[])
    c = cells[i]
    return c.status === :computed ? c.group : nothing
end

serre_cells(maxdeg::Integer) = [(p, n - p) for n in 0:Int(maxdeg) for p in 0:n]

# the bookkeeping of the pages: for each page r with a next one (E^{r+1}, or E^infinity after the page the run converged at), every cell of total degree < maxdeg
function bookkeeping_checks(pages, einf, converged, maxdeg)
    out = Dict{String,Any}()
    at(cs) = Dict((c.p, c.q) => c for c in cs)
    for r in eachindex(pages)
        nxt = r < length(pages) ? pages[r + 1] : converged == r ? einf : nothing
        nxt === nothing && continue
        cur = at(pages[r]); nx = at(nxt)
        ok = true; any_checked = false
        for ((p, q), c) in cur
            p + q < maxdeg || continue
            n = get(nx, (p, q), nothing)
            src = q - r + 1 >= 0 ? get(cur, (p + r, q - r + 1), nothing) : nothing
            (c.status === :computed && n !== nothing && n.status === :computed && (src === nothing || src.status === :computed)) || continue
            (c.dr === nothing && p + q >= 1) && continue
            any_checked = true
            rk_out = c.dr === nothing ? 0 : c.dr_rank
            rk_in = src === nothing || src.dr === nothing ? 0 : src.dr_rank
            ok &= n.group.free_rank == c.group.free_rank - rk_out - rk_in
            if c.group.free_rank == 0 && n.group.free_rank == 0
                ker = c.dr === nothing ? c.group : c.dr[1]
                im = src === nothing || src.dr === nothing ? AbelianGroup(0, Int[]) : src.dr[2]
                ok &= tors_order(ker) == checked_mul(tors_order(n.group), tors_order(im))
            end
        end
        any_checked && (out[string(r)] = ok ? "pass" : "fail")
    end
    return out
end

"""
    serre_pages(fibration, maxdeg; rmax = :converge, exec = nothing, budget = nothing, verbose = true) -> SerrePagesResult

The Serre spectral sequence of `fibration` (`path_loop_fibration(X)` or `tower_fibration(X, k)`) in the total degrees `0..maxdeg`. It computes

- the pages ``E^{r}_{p,q}`` for ``p, q \\ge 0``, where ``p`` is the degree in the base and ``q`` the degree in the fibre;
- the differentials ``d^{r}: E^{r}_{p,q} \\to E^{r}_{p-r,q+r-1}``: kernel, image, cokernel, and rank over ``\\mathbb{Q}``;
- ``E^{\\infty}``;
- the homology ``H_{n}`` of the total space from the same complex, and the convergence level of each degree,

with the checks of `SerrePagesResult`.

`rmax = :converge` computes the pages until one equals ``E^{\\infty}`` in every cell. An integer `rmax` computes the pages `1..rmax`. A small example is `serre_pages(tower_fibration(sphere(2), 2), 5)`, the Hopf fibration.

**Coefficients and stops.** The groups are computed on the integer lattices of the filtered complex in growing widths (`Int`, then `Int128`, then `BigInt`). A cell whose group does not fit in `Int` is `:overflow`, and the run goes on with the other cells. A budget stop or an interruption stops the run at that cell, or at `"build"` while the fibration is built. The cells after it are `:not_computed`.

`to_dict(r)` is canonical: it does not depend on the workers or on the bypass of the bottom perturbation.

**Method.** The filtration of the twisted tensor product by the degree of the base.

**Reference.** Serre, Ann. of Math. 54 (1951); McCleary, A User's Guide to Spectral Sequences, Chapter 5.

**Example**
```julia
julia> serre_pages(tower_fibration(sphere(2), 2), 4)
```

The fibration is ``K(\\mathbb{Z}, 1) \\to S^{2}\\langle 3\\rangle \\to S^{2}``. The differential ``d^{2}`` kills ``E^{2}_{2,0} = \\mathbb{Z}`` against ``E^{2}_{0,1} = \\mathbb{Z}``.
"""
function serre_pages(fib::SerreFibration, maxdeg::Integer; rmax::Union{Integer,Symbol} = :converge, exec::Union{Nothing,ExecutionConfig} = nothing,
                     budget::Union{Nothing,ResourceBudget} = nothing, verbose::Bool = true, progress_io::IO = stderr)
    maxdeg >= 0 || throw(ArgumentError("serre_pages: maxdeg = $maxdeg should not be negative"))
    (rmax === :converge || (rmax isa Integer && rmax >= 1)) || throw(ArgumentError("serre_pages: rmax = $(repr(rmax)) should be :converge or a positive integer"))
    cfg = exec === nothing ? default_execution() : exec
    scheduler_hint(cfg)
    run_exec = budget === nothing ? cfg : nothing
    budget === nothing && (budget = resource_budget(cfg))
    started = time_ns()
    progress = Progress(progress_io, verbose, started)
    pik = Ref{Union{Nothing,AbelianGroup}}(nothing)
    build = () -> begin
        E, g = serre_total_effective_homology(fib)
        pik[] = g
        F = watch!(filtered_complex(E.right_complex, tensor_product_flin(E.right_complex); name = "serre($(fibration_total_name(fib)))"))
        check_filtration(F, maxdeg + 1)
        F
    end
    label = fib.kind === :path_loop ? "Serre spectral sequence of Ω$(fib.space.name) → P$(fib.space.name) → $(fib.space.name)" :
                                      "Serre spectral sequence of stage $(fib.k) of the tower of $(fib.space.name)"
    run = compute_pages(build, _ -> serre_cells(maxdeg), maxdeg, rmax, cfg, budget, started, progress; label)
    checks = Dict{String,Any}("assembly" => run.assembly, "bookkeeping" => bookkeeping_checks(run.pages, run.einf, run.converged, maxdeg))
    if fib.kind === :path_loop && all(c -> c.status === :computed, run.einf) && !isempty(run.einf)
        ok = all(c -> c.group == ((c.p, c.q) == (0, 0) ? AbelianGroup(1, Int[]) : AbelianGroup(0, Int[])), run.einf)
        ok &= all(((n, h),) -> h === nothing || h == (n == 0 ? AbelianGroup(1, Int[]) : AbelianGroup(0, Int[])), zip(0:maxdeg, run.homology))
        checks["path_loop"] = ok ? "pass" : "fail"
    end
    cancel_requested() && clear_cancel!()
    return SerrePagesResult(fib, pik[], Int(maxdeg), rmax isa Integer ? Int(rmax) : rmax, run.pages, run.einf, run.homology, run.convergence, run.converged, checks, run.stop,
                            (time_ns() - started) / 1e9, max(budget_peak_rss(), current_rss()), budget, teocalli_provenance(), run_exec)
end

"The status string of the run: `complete`, or the status of the first cell or degree that was not computed (`over_budget(memory)`, `interrupted`, `overflow`, `not_computed`)."
serre_outcome(r::SerrePagesResult) = pages_outcome(r.stop, r.einf, r.pages, r.homology)

"Whether every check that ran passed."
checks_pass(r::SerrePagesResult) = all(v -> v isa AbstractDict ? all(==("pass"), values(v)) : v == "pass", values(r.checks))

function fibration_dict(f::SerreFibration, pik)
    d = Dict{String,Any}("kind" => String(f.kind), "space" => f.space.name, "recipe" => deepcopy(f.space.recipe), "base" => fibration_base(f), "fibre" => fibration_fibre(f, pik),
                         "total" => fibration_total_name(f))
    if f.kind === :tower
        d["k"] = f.k
        d["pi_k"] = pik === nothing ? nothing : group_dict(pik)
    end
    return d
end

"""
    to_dict(r::SerrePagesResult; run = false) -> Dict{String,Any}

The canonical form (schema `teocalli-serre-pages/1`; with `run = true`, `teocalli-serre-pages-run/1` with the cost, the budget, the configuration and the provenance): the fibration (kind, space, recipe,
base, fibre, total, and for a tower stage `k` and the computed ``\\pi_{k}``), `maxdeg`, `rmax`, the pages (`pages["r"]["p,q"]`: status, group, the differential leaving the cell), `einf`, `homology`, `convergence`,
`converged`, the checks and the stop. It depends on the input and the options only.
"""
function to_dict(r::SerrePagesResult; run::Bool = false)
    out = Dict{String,Any}("schema" => run ? "teocalli-serre-pages-run/1" : "teocalli-serre-pages/1", "fibration" => fibration_dict(r.fibration, r.pi_k), "maxdeg" => r.maxdeg,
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

fibration_text(r::SerrePagesResult) = string(fibration_fibre(r.fibration, r.pi_k), " → ", fibration_total_name(r.fibration), " → ", fibration_base(r.fibration))

function Base.show(io::IO, r::SerrePagesResult)
    print(io, "SerrePagesResult(", fibration_text(r), ", total degrees 0..", r.maxdeg, ", ", length(r.pages), " pages, ", serre_outcome(r), ")")
end

# one page as a chart: a row per q from maxdeg down to 0, a column per p (0 printed as ·; blank outside p + q <= maxdeg)
function show_serre_page(io::IO, cells::Vector{SpectralCell}, maxdeg::Integer)
    isempty(cells) && return
    at = Dict((c.p, c.q) => cell_text(c) for c in cells)
    w = max(4, maximum(length, values(at)))
    for q in maxdeg:-1:0
        println(io, "    ", lpad(string(q), 3), " │ ", join((lpad(get(at, (p, q), ""), w) for p in 0:maxdeg), " "))
    end
    println(io, "        └", "─"^((w + 1) * (maxdeg + 1)))
    println(io, "      q/p  ", join((lpad(string(p), w) for p in 0:maxdeg), " "))
end

function Base.show(io::IO, ::MIME"text/plain", r::SerrePagesResult)
    conv = r.converged === nothing ? "" : " (E^$(r.converged) = E^infinity)"
    stage = r.fibration.kind === :tower ? " (stage $(r.fibration.k) of the Whitehead tower of $(r.fibration.space.name))" : " (path-loop fibration)"
    println(io, "Serre spectral sequence of ", fibration_text(r), stage, ", total degrees 0..", r.maxdeg, ": pages 1..", length(r.pages), conv)
    for (k, pg) in enumerate(r.pages)
        println(io, "  E^", k, ":"); show_serre_page(io, pg, r.maxdeg)
        rks = [c for c in pg if c.dr_rank !== nothing && c.dr_rank > 0]
        isempty(rks) || println(io, "  rank of d^", k, " over Q: ", join(("($(c.p),$(c.q)) $(c.dr_rank)" for c in rks), ", "))
        nz = nonzero_differentials(pg)
        isempty(nz) || println(io, "  d^", k, " nonzero from: ", join(nz, ", "))
    end
    println(io, "  E^infinity:"); show_serre_page(io, r.einf, r.maxdeg)
    hs = [h === nothing ? "?" : sprint(show, MIME"text/plain"(), h) for h in r.homology]
    println(io, "  H_n(", fibration_total_name(r.fibration), ") for n = 0..", r.maxdeg, ": ", join(hs, ", "))
    for (name, v) in sort!(collect(r.checks); by = first)
        v isa AbstractDict ? (isempty(v) || println(io, "  check ", name, ": ", all(==("pass"), values(v)) ? "pass" : "FAIL at " * join(sort([k for (k, x) in v if x != "pass"]), ", "), " (", length(v), ")")) :
                             println(io, "  check ", name, ": ", v)
    end
    out = serre_outcome(r)
    out == "complete" || print(io, "  Stopped: ", out)
end
