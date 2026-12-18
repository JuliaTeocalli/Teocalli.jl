# SPDX-License-Identifier: GPL-3.0-or-later
# Canonical facet files (<stem>.txt): one facet per line, comma-separated vertex ids.
# Used by Teocalli.Pi1 and by the algebra core.

using SHA

"""
    read_facets(path) -> Vector{Vector{Int}}

Parse a canonical facet file: one facet per line, comma-separated vertex ids. Blank lines are skipped; each facet is sorted.
"""
function read_facets(path::AbstractString)
    facets = Vector{Int}[]
    for line in eachline(path)
        s = strip(line)
        isempty(s) && continue
        push!(facets, sort!([parse(Int, t) for t in split(s, ',')]))
    end
    return facets
end

"SHA-256 (hex) of the bytes of a facet file, the `facets_sha256` that identifies a catalogue entry."
facets_sha256(path::AbstractString) = bytes2hex(open(sha256, path))
