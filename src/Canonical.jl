# SPDX-License-Identifier: GPL-3.0-or-later
# Canonical forms of the results:`to_dict` (plain values, defined with each type), `canonical_json` (sorted keys, one byte sequence per value), and the readable
# `show(io, MIME"text/plain", x)` of the groups, homology, degrees, stage records, gate results and model information.
# Method: serialisation of typed values; ref: RFC 8259 (JSON); canonical form = object keys in sorted order, no insignificant whitespace.

import JSON3

"""
    canonical_json(x) -> String

JSON text of plain values (`Dict` with string keys, vectors, strings, numbers, `Bool`, `nothing`, symbols as strings) with the keys of every object in sorted order and no
whitespace, so that equal values give the same bytes whatever the order in which a `Dict` was filled. Non-finite floats become `null`.
"""
canonical_json(x) = (io = IOBuffer(); write_canonical(io, x); String(take!(io)))

function write_canonical(io::IO, x::AbstractDict)
    print(io, '{')
    for (i, (k, v)) in enumerate(sort!(Pair{String,Any}[string(k) => v for (k, v) in x]; by = first))
        i > 1 && print(io, ',')
        print(io, JSON3.write(k), ':')
        write_canonical(io, v)
    end
    print(io, '}')
end
function write_canonical(io::IO, x::Union{AbstractVector,Tuple})
    print(io, '[')
    for (i, v) in enumerate(x)
        i > 1 && print(io, ',')
        write_canonical(io, v)
    end
    print(io, ']')
end
write_canonical(io::IO, x::Nothing) = print(io, "null")
write_canonical(io::IO, x::Bool) = print(io, x ? "true" : "false")
write_canonical(io::IO, x::Symbol) = print(io, JSON3.write(String(x)))
write_canonical(io::IO, x::AbstractString) = print(io, JSON3.write(String(x)))
write_canonical(io::IO, x::Integer) = print(io, x)
write_canonical(io::IO, x::AbstractFloat) = print(io, isfinite(x) ? repr(Float64(x)) : "null")

# ---- AbelianGroup and Homology ------------------------------------------------------------------------------------------------------------------------------------
"The canonical form of an abelian group: `free_rank` and the sorted `torsion` (invariant factors)."
to_dict(a::AbelianGroup) = group_dict(a)

"""
    to_dict(H::Homology) -> Dict{String,Any}

The canonical form of ``H_{n}``: the group, the moduli of the summands, the width of the linear algebra, the size of the dense remainder and the hash of the cocycles (`cocycle_hash`).
The cycles and cocycles themselves are not serialised (they are the size of the complex).
"""
function to_dict(H::Homology)
    return Dict{String,Any}("degree" => H.degree, "group" => to_dict(H.group), "moduli" => copy(H.moduli), "coefficients" => String(H.coefficients),
                            "remainder" => Dict{String,Any}("gens" => H.remainder.gens, "rank_A" => H.remainder.rank_A, "cols_B" => H.remainder.cols_B),
                            "cocycle_hash" => cocycle_hash(H), "summands" => length(H.moduli))
end

function Base.show(io::IO, H::Homology)
    print(io, "Homology(H_", H.degree, " = ", H.group, ")")
end
function Base.show(io::IO, ::MIME"text/plain", H::Homology)
    println(io, "H_", H.degree, " = ", sprint(show, MIME"text/plain"(), H.group))
    isempty(H.moduli) && return print(io, "  no summands")
    println(io, "  ", length(H.moduli), " summand", length(H.moduli) == 1 ? "" : "s", " with a cycle and a cocycle each; orders ", join((m == 0 ? "Z" : "Z/$m" for m in H.moduli), ", "))
    print(io, "  linear algebra in ", H.coefficients, "; dense remainder ", H.remainder.gens, " generators (rank of d_n ", H.remainder.rank_A, ", ", H.remainder.cols_B, " columns of d_(n+1))")
end

# ---- degrees, stage records --------------------------------------------------------------------------------------------------------------------------------------
function Base.show(io::IO, ::MIME"text/plain", d::HomotopyDegree)
    if d.status === :computed
        println(io, "pi_", d.k, " = ", sprint(show, MIME"text/plain"(), d.group), "  (stage ", d.stage, ", ", d.route === :product ? "one stage per degree" : "one stage per summand", ", ",
                round(d.seconds; digits = 2), " s)")
        d.coefficients === :Int || println(io, "  the linear algebra needed ", d.coefficients, " coefficients")
        iv = get(d.checks, "stage_identities", nothing)
        iv === nothing || println(io, "  identity checks (", iv["mode"], "): ", iv["verdict"])
        d.record === nothing || print(io, "  ", sprint(show, MIME"text/plain"(), d.record))
    else
        print(io, "pi_", d.k, ": ", d.status === :over_budget ? "over budget ($(d.limit))" : String(d.status), isempty(d.reason) ? "" : " - " * first(d.reason, 300))
    end
end

function Base.show(io::IO, ::MIME"text/plain", r::StageRecord)
    println(io, "stage ", r.stage, " = X<", r.k, ">: ", isempty(r.killed) ? "the base" : "built by killing " * join(("pi_$(x.n) = " * sprint(show, MIME"text/plain"(), x.group) for x in r.killed), ", "))
    print(io, "  H_1..H_", length(r.homology), " = ", join((sprint(show, MIME"text/plain"(), g) for g in r.homology), ", "), r.cocycle_hash === nothing ? "" : "; cocycles " * first(r.cocycle_hash, 12))
end
Base.show(io::IO, r::StageRecord) = print(io, "StageRecord(stage ", r.stage, ", X<", r.k, ">)")

# ---- model information -------------------------------------------------------------------------------------------------------------------------------------------
"""
    to_dict(m::ModelInfo) -> Dict{String,Any}

The canonical form of the information on an input model: its kind, the number of nondegenerate simplices of each dimension, the collapsed faces and the base vertices.
"""
function to_dict(m::ModelInfo)
    return Dict{String,Any}("kind" => String(m.kind), "counts" => Int[length(c) for c in m.cells], "collapsed_faces" => length(m.lset), "bases" => m.nbases)
end
Base.show(io::IO, m::ModelInfo) = print(io, "ModelInfo(:", m.kind, ", ", join((length(c) for c in m.cells), " + "), " cells)")
function Base.show(io::IO, ::MIME"text/plain", m::ModelInfo)
    println(io, "Input model (", m.kind, ")")
    println(io, "  nondegenerate simplices by dimension: ", join(("$(d - 1): $(length(c))" for (d, c) in enumerate(m.cells)), ", "))
    print(io, "  ", length(m.lset), " collapsed faces, ", m.nbases, " base vert", m.nbases == 1 ? "ex" : "ices")
end

# ---- readable run summaries --------------------------------------------------------------------------------------------------------------------------------------
"One line naming the status of a degree as the reports do: computed, over_budget(memory), interrupted, overflow, not_computed, limitation."
status_label(d::HomotopyDegree) = d.status === :over_budget && d.limit !== nothing ? "over_budget($(d.limit))" : String(d.status)
