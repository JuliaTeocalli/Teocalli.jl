# SPDX-License-Identifier: GPL-3.0-or-later
# The pages of a spectral sequence of a filtered complex as a guarded run: the cell type, the stop of a cell, the loop over the pages until they stop changing, the homology of the
# filtered complex and its convergence levels, the assembly of E^infinity, and the printing of a page. The Eilenberg-Moore pages and the Serre pages use it.
# The groups and differentials of single cells come from the filtered complex; this file runs them over every cell, under the budget, with the stops and the checks.
# Method: the spectral sequence of a filtered chain complex; ref: McCleary, A User's Guide to Spectral Sequences, 2nd ed., Chapter 2.

"""
    SpectralCell

One entry ``E^{r}_{p,q}`` of a page (`r = 0` stands for ``E^{\\infty}``): `status` (`:computed`, `:over_budget` with `limit`, `:interrupted`, `:overflow`, `:not_computed` after a stop), the `group`, and for a page ``r \\ge 1``
the differential ``d^{r}: E^{r}_{p,q} \\to E^{r}_{p-r,q+r-1}`` leaving it as `(kernel, image, cokernel)` and its rank over ``\\mathbb{Q}`` (`dr_rank`); `coefficients` is the width the lattices needed.
"""
struct SpectralCell
    r::Int
    p::Int
    q::Int
    status::Symbol
    group::Union{Nothing,AbelianGroup}
    limit::Union{Nothing,Symbol}
    dr::Union{Nothing,NTuple{3,AbelianGroup}}
    dr_rank::Union{Nothing,Int}
    reason::String
    coefficients::Symbol
end


# the rank over Q of d^r on the presented groups: rank [M | R_t^T] - rank R_t
function dr_rank_q(m::DifferentialMap)
    kt = Nemo.ncols(m.tgt.B); k = Nemo.ncols(m.src.B)
    (k == 0 || kt == 0) && return 0
    M = Matrix{BigInt}(m.M); R = Matrix{BigInt}(transpose(m.tgt.rels))
    rk(A) = (size(A, 1) == 0 || size(A, 2) == 0) ? 0 : Int(Nemo.rank(Nemo.matrix(Nemo.ZZ, A)))
    return rk(hcat(M, R)) - rk(R)
end

# one guarded step of the run: (status, limit, reason) of an exception it throws; other exceptions propagate
function spectral_sequence_stop(e)
    e isa OverBudget && return (:over_budget, e.limit, e.what)
    (e isa Interrupted || e isa InterruptException) && return (:interrupted, nothing, e isa Interrupted ? e.what : "interrupted by Ctrl-C")
    e isa OverflowError && return (:overflow, nothing, "integer overflow: $(e.msg)")
    rethrow()
end
const eilenberg_moore_stop = spectral_sequence_stop

"""
    compute_pages(build, cells_of, maxdeg, rmax, cfg, budget, started, progress; label) -> NamedTuple

The guarded run shared by the page functions. Inside the execution configuration `cfg` and the budget, `build()` returns the `FilteredComplex` (a stop there is at `"build"`), `cells_of(F)` the
cells `(p, q)` of the total degrees `0..maxdeg`; then ``E^{\\infty}``, the pages `1..` until one equals ``E^{\\infty}`` in every cell (`rmax = :converge`) or up to `rmax`, and the homology of the complex
with the convergence level of each degree. A cell that overflows in every width is `:overflow` and the run goes on; a budget stop or an interruption stops the run there, and every cell
after it is `:not_computed` (`:interrupted` after an interruption). Returns `(F, pages, einf, homology, convergence, converged, stop, assembly)`; `assembly[n]` is `"pass"` when the free ranks of
``E^{\\infty}`` in total degree `n` add up to that of ``H_{n}`` and the torsion orders multiply to its order, `"fail"` otherwise (absent where a cell or ``H_{n}`` was not computed).
"""
function compute_pages(build, cells_of, maxdeg::Integer, rmax::Union{Integer,Symbol}, cfg::ExecutionConfig, budget::ResourceBudget, started::UInt64, progress; label::AbstractString)
    width = Threads.Atomic{Int}(1)
    pages = Vector{SpectralCell}[]; einf = SpectralCell[]
    homology = Union{Nothing,AbelianGroup}[nothing for _ in 0:maxdeg]
    convergence = Dict{Int,Int}(); converged = nothing
    stopped = Ref{Union{Nothing,Tuple{Symbol,String}}}(nothing)     # (status of the cells after the stop, reason)
    stop = Ref{Union{Nothing,Dict{String,Any}}}(nothing)
    note_stop!(st, lim, why, at) = stop[] === nothing && (stop[] = Dict{String,Any}("status" => String(st), "limit" => lim === nothing ? nothing : String(lim), "reason" => why, "at" => at))
    F = nothing
    # one cell: the group of E^r_{p,q} (r = 0: E^infinity, at the level `rinf`) and, for a page, the differential leaving it
    function cell(r, p, q, rinf)
        if stopped[] !== nothing
            return SpectralCell(r, p, q, stopped[][1], nothing, nothing, nothing, nothing, stopped[][2], :Int)
        end
        width[] = 1
        try
            g = spectral_sequence_group(F, r == 0 ? rinf : r, p, q)
            dr = nothing; rk = nothing
            if r >= 1 && p + q >= 1
                m = dr_map(F, r, p, q)
                dr = dr_invariants(m); rk = dr_rank_q(m)
            end
            return SpectralCell(r, p, q, :computed, g, nothing, dr, rk, "", width_name(COEFF_TYPES[width[]]))
        catch e
            st, lim, why = spectral_sequence_stop(e)
            st === :overflow || (stopped[] = (st === :interrupted ? :interrupted : :not_computed, "not reached: the run stopped at E^$(r == 0 ? "infinity" : r)_{$p,$q}");
                                 note_stop!(st, lim, why, "E^$(r == 0 ? "infinity" : r)_{$p,$q}"))
            return SpectralCell(r, p, q, st, nothing, lim, nothing, nothing, "E^$(r == 0 ? "infinity" : r)_{$p,$q}: $why", width_name(COEFF_TYPES[width[]]))
        end
    end
    with_execution(cfg) do
    with_budget(budget; started_ns = started) do
    Base.ScopedValues.with(ACTIVE_WIDTH => width) do
        try
            progress_line!(progress, "building the $label")
            F = build()
        catch e
            st, lim, why = spectral_sequence_stop(e)
            stopped[] = (st === :interrupted ? :interrupted : :not_computed, "not reached: the spectral sequence was not built ($(String(st))$(lim === nothing ? "" : "/" * String(lim)): $why)")
            note_stop!(st, lim, why, "build")
        end
        cells = F === nothing ? Tuple{Int,Int}[] : cells_of(F)
        rinf = F === nothing ? 1 : einf_index(F, maxdeg)
        progress_line!(progress, "computing E^infinity of the $label ($(length(cells)) cells)")
        append!(einf, [cell(0, p, q, rinf) for (p, q) in cells])
        top = rmax === :converge ? rinf : Int(rmax)
        for r in 1:top
            stopped[] === nothing || break
            progress_line!(progress, "computing E^$r of the $label")
            page = [cell(r, p, q, rinf) for (p, q) in cells]
            push!(pages, page)
            same = all(((a, b),) -> a.status === :computed && b.status === :computed && a.group == b.group, zip(page, einf))
            if same && converged === nothing
                converged = r
                rmax === :converge && break
            end
        end
        for n in 0:Int(maxdeg)
            stopped[] === nothing || break
            try
                homology[n + 1] = homology_group(F.C, n)
                convergence[n] = spectral_sequence_convergence(F, n)
            catch e
                st, lim, why = spectral_sequence_stop(e)
                st === :overflow || (stopped[] = (st === :interrupted ? :interrupted : :not_computed, "not reached: H_$n: $why"))
                note_stop!(st, lim, why, "H_$n")
            end
        end
    end
    end
    end
    # the assembly of E^infinity: in every total degree the free ranks add up and the torsion orders multiply to those of H_n
    asm = Dict{String,Any}()
    for n in 0:Int(maxdeg)
        H = homology[n + 1]; cs = [c for c in einf if c.p + c.q == n]
        (H === nothing || any(c -> c.status !== :computed, cs)) && continue
        fr = sum(c -> c.group.free_rank, cs; init = 0); to = reduce(checked_mul, (tors_order(c.group) for c in cs); init = 1)
        asm[string(n)] = fr == H.free_rank && to == tors_order(H) ? "pass" : "fail"
    end
    return (; F, pages, einf, homology, convergence, converged, stop = stop[], assembly = asm)
end

"The status string of a run from its `stop` and its cells: `complete`, or the status of the first cell or degree that was not computed (`over_budget(memory)`, `interrupted`, `overflow`, `not_computed`)."
function pages_outcome(stop, einf, pages, homology)
    if stop !== nothing && (stop["status"] != "overflow" || stop["at"] == "build")          # an overflow stops the run only while the spectral sequence is built
        return stop["status"] == "over_budget" ? string("over_budget(", stop["limit"], ")") : stop["status"]
    end
    for c in Iterators.flatten((einf, Iterators.flatten(pages)))
        c.status === :computed && continue
        c.status === :over_budget && return string("over_budget(", c.limit, ")")
        return String(c.status)
    end
    any(isnothing, homology) && return "not_computed"
    return "complete"
end

function to_dict(c::SpectralCell)
    e = Dict{String,Any}("status" => String(c.status))
    c.group === nothing || (e["group"] = group_dict(c.group))
    c.limit === nothing || (e["limit"] = String(c.limit))
    c.status === :computed || isempty(c.reason) || (e["reason"] = c.reason)
    if c.dr !== nothing
        e["d"] = Dict{String,Any}("kernel" => group_dict(c.dr[1]), "image" => group_dict(c.dr[2]), "cokernel" => group_dict(c.dr[3]), "rank_q" => c.dr_rank)
    end
    c.status === :computed && (e["coefficients"] = String(c.coefficients))
    return e
end
cells_dict(cs) = Dict{String,Any}("$(c.p),$(c.q)" => to_dict(c) for c in cs)

# the text of a cell in a chart: the group (0 printed as ·) or the status
cell_text(c::SpectralCell) = c.status === :computed ? (iszero_group(c.group) ? "·" : sprint(show, MIME"text/plain"(), c.group)) : c.status === :over_budget ? "budget" : String(c.status)

# the nonzero differentials of a page: "(p,q) image G" for each cell whose d^r has a nonzero image
function nonzero_differentials(pg::Vector{SpectralCell})
    nz = [c for c in pg if c.dr_rank !== nothing && !iszero_group(c.dr[2])]
    return [string("(", c.p, ",", c.q, ") image ", sprint(show, MIME"text/plain"(), c.dr[2])) for c in nz]
end
