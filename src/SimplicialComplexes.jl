# SPDX-License-Identifier: GPL-3.0-or-later
# Oriented simplicial chain complex of a finite simplicial complex given by facets.
# Method: oriented simplicial chains, d[v_0 ... v_n] = sum_i (-1)^i [v_0 ... omit v_i ... v_n] with vertices ascending;
# ref: Munkres, Elements of Algebraic Topology, Section 5 (Theorem 5.1 and the boundary operator).
# The simplicial-set model of the same complex (`input_model`) has a chain complex normalised by degeneracies; for a simplicial complex
# the two chain complexes are quasi-isomorphic (they have the same homology).

"""
    simplicial_chain_complex(facets; name = "") -> ChainComplex

The chain complex of the simplicial complex whose maximal faces are `facets` (vectors of non-negative integer vertex ids; each is
sorted). A generator of degree n is the sorted vertex tuple of an n-simplex, stored padded with -1 to the largest facet size K as
an isbits `NTuple{K,Int32}`; a basis is sorted lexicographically. The complex is effective, with maximum degree not truncated and
zero above the dimension.
"""
function simplicial_chain_complex(facets::AbstractVector{<:AbstractVector{<:Integer}}; name::AbstractString = "")
    isempty(facets) && throw(ArgumentError("no facets"))
    K = maximum(length, facets)
    all(f -> !isempty(f) && all(>=(0), f), facets) || throw(ArgumentError("facets must be non-empty with non-negative vertex ids"))
    return _simplicial_chain_complex(Val(K), facets, String(name))
end

function _simplicial_chain_complex(::Val{K}, facets, name::String) where {K}
    G = NTuple{K,Int32}
    faces = [Set{G}() for _ in 1:K]
    for f in facets
        v = sort!(Int32.(f))
        for k in 1:length(v) - 1
            v[k] == v[k + 1] && throw(ArgumentError("facet $f repeats a vertex"))
        end
        m = length(v)
        for mask in 1:(1 << m) - 1
            s = Int32[v[i] for i in 1:m if (mask >> (i - 1)) & 1 == 1]
            push!(faces[length(s)], ntuple(j -> j <= length(s) ? s[j] : Int32(-1), Val(K)))
        end
    end
    bydeg = [sort!(collect(S)) for S in faces]
    M = graded_module(G; basis = n -> (0 <= n < K ? bydeg[n + 1] : G[]), name = name)
    dfn = function (n, g)
        out = Vector{Tuple{G,Int}}(undef, n + 1)
        for i in 1:n + 1
            h = ntuple(j -> j < i ? g[j] : (j <= n ? g[j + 1] : Int32(-1)), Val(K))
            out[i] = (h, isodd(i) ? 1 : -1)
        end
        return out
    end
    return chain_complex(M, dfn; name = name)
end

"Read a canonical facet file and build its chain complex."
simplicial_chain_complex(path::AbstractString; name::AbstractString = basename(path)) =
    simplicial_chain_complex(read_facets(path); name = name)

"The numbers of simplices by dimension, `[f_0, f_1, ...]` (empty trailing degrees dropped)."
function f_vector(C::ChainComplex)
    f = Int[]
    n = 0
    while true
        c = generator_count(C, n)
        c == 0 && break
        push!(f, c)
        n += 1
    end
    return f
end

"The Euler characteristic `sum (-1)^n f_n`."
euler_characteristic(C::ChainComplex) = sum(((-1)^(n - 1) * c for (n, c) in enumerate(f_vector(C))); init = 0)
