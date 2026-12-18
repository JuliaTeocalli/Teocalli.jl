# SPDX-License-Identifier: GPL-3.0-or-later
# Discrete vector fields on an effective chain complex (a greedy pairing on each boundary matrix, filtered to an admissible field)
# and the reduction onto the critical cells.
# Method: algebraic discrete Morse theory; ref: Sergeraert and Romero, "Discrete vector fields and fundamental algebraic topology"
# (2010), Theorem on the reduction of a complex with an admissible vector field; Sköldberg, "Morse theory from an algebraic viewpoint",
# Trans. AMS 358 (2006); Kozlov, "Combinatorial Algebraic Topology", Ch. 11.
#
# A vector field on C is a set of pairs (a, b), a a generator of degree m - 1 and b of degree m, each generator in at most one pair, with
# d b = eps a + ..., eps = +-1. It is admissible if no closed V-path exists: the graph on the pairs of one degree with an edge (a, b) -> (a', b')
# when a' != a occurs in d b has no cycle. Eliminating the pairs of an admissible field, in any order, keeps every remaining pair a unit
# (a changed coefficient needs a closed V-path), and the result is the reduction C => the critical cells (`elimination_reduction`
# with a given pivot sequence). The greedy rule of `m_vf` is a heuristic that does not guarantee admissibility, so its pairs are filtered.
#
# `vector_field` runs `m_vf` degree by degree (rows already paired downwards are not offered again), keeps only unit entries, and
# drops every pair lying on a cycle of the V-path graph (all pairs of a non-trivial strongly connected component), counting them.

"""
    m_vf(columns, nrows) -> Vector{Tuple{Int,Int}}

The pairs `(row, column)` (1-based) that the greedy rule picks: column by column, the first invertible entry whose row is not yet a
source, unless the row already occurs in a paired column and some row of the column is a source. `columns[j]` is the list of
`(row, value)` of column `j`; a value 2 marks a non-invertible entry (anything else is invertible). At most one pair per column; a row
is the row of at most one pair.
"""
function m_vf(columns::AbstractVector, nrows::Integer)
    status = zeros(Int, nrows)                       # 0 unused, 1 source, 2 minimal
    vf = Tuple{Int,Int}[]
    for (j, col) in enumerate(columns)
        isempty(col) && continue
        rows = Int[r for (r, _) in col]
        for (rowi, term) in col
            term == 2 && continue
            st = status[rowi]
            st == 1 && continue
            if st == 2 && any(item -> status[item] == 1, rows)
                continue
            end
            push!(vf, (rowi, j))
            for item in rows
                status[item] == 0 && (status[item] = 2)
            end
            status[rowi] = 1
            break
        end
    end
    return vf
end

"""
    acyclic_pairs(D, pairs) -> (kept, dropped)

The pairs `(a, b)` (row, column of the sparse matrix `D`) that lie on no cycle of the V-path graph (edge `(a, b) -> (a', b')` when
`a' != a` has a non-zero entry in column `b` and `(a', b')` is a pair); every pair of a strongly connected component with more than one
pair is dropped. Order of `pairs` kept.
"""
function acyclic_pairs(D::SparseMatrixCSC, pairs::AbstractVector{Tuple{Int,Int}})
    n = length(pairs)
    pair_of_row = Dict{Int,Int}(a => k for (k, (a, _)) in enumerate(pairs))
    adj = [Int[] for _ in 1:n]
    for (k, (a, b)) in enumerate(pairs), r in rowvals(D)[nzrange(D, b)]
        r == a && continue
        j = get(pair_of_row, Int(r), 0)
        j == 0 || push!(adj[k], j)
    end
    # Tarjan, iterative
    index = zeros(Int, n); low = zeros(Int, n); onstack = falses(n); comp = zeros(Int, n)
    stack = Int[]; counter = 0; ncomp = 0
    for root in 1:n
        index[root] == 0 || continue
        work = Tuple{Int,Int}[(root, 1)]
        while !isempty(work)
            v, i = pop!(work)
            if i == 1
                counter += 1; index[v] = counter; low[v] = counter; push!(stack, v); onstack[v] = true
            end
            descended = false
            while i <= length(adj[v])
                w = adj[v][i]; i += 1
                if index[w] == 0
                    push!(work, (v, i)); push!(work, (w, 1)); descended = true; break
                elseif onstack[w]
                    low[v] = min(low[v], index[w])
                end
            end
            descended && continue
            if low[v] == index[v]
                ncomp += 1
                while true
                    w = pop!(stack); onstack[w] = false; comp[w] = ncomp
                    w == v && break
                end
            end
            if !isempty(work)
                u = work[end][1]
                low[u] = min(low[u], low[v])
            end
        end
    end
    size_of = zeros(Int, ncomp)
    for v in 1:n
        size_of[comp[v]] += 1
    end
    kept = Tuple{Int,Int}[]; dropped = Tuple{Int,Int}[]
    for (k, p) in enumerate(pairs)
        push!(size_of[comp[k]] == 1 ? kept : dropped, p)
    end
    return kept, dropped
end

"""
    vector_field(C, N) -> (pairs, dropped)

An admissible discrete vector field of the effective complex `C` (generators in degrees `0..N`): the pairs `(m, a, b)` (`a` of degree
`m - 1`, `b` of degree `m`, unit coefficient), and the number of pairs dropped because they lay on a cycle of V-paths (`m_vf` run per degree and filtered, see the header).
"""
function vector_field(C::ChainComplex, N::Integer)
    N = Int(N)
    is_effective(C) || throw(ArgumentError("vector_field: $(C.name) is not effective"))
    paired_down = [falses(generator_count(C, k)) for k in 0:N]
    pairs = Tuple{Int,Int,Int}[]
    dropped = 0
    for m in 1:N
        D = dmatrix(C, m)
        columns = [Tuple{Int,Int}[(Int(r), (abs(v) == 1 && !paired_down[m][r]) ? 1 : 2) for (r, v) in zip(rowvals(D)[nzrange(D, j)], nonzeros(D)[nzrange(D, j)])]
                   for j in 1:size(D, 2)]
        cand = m_vf(columns, size(D, 1))
        kept, drop = acyclic_pairs(D, cand)
        dropped += length(drop)
        for (a, b) in kept
            push!(pairs, (m, a, b))
            paired_down[m + 1][b] = true
        end
    end
    return pairs, dropped
end

"""
    vector_field_reduction(C, N) -> Reduction

The reduction `C => C_crit` onto the critical cells (those in no pair) of `vector_field(C, N)`, by eliminating its pairs. `origin` is
`(:vector_field_reduction, kept, pairs, dropped)`; `kept[n + 1]` are the original ids of the critical cells of degree `n`.

**Method.** Algebraic discrete Morse theory (see the header); the pairs from `vector_field`.
"""
function vector_field_reduction(C::ChainComplex, N::Integer)
    pairs, dropped = vector_field(C, N)
    ρ = elimination_reduction(C, N; pivots = pairs)
    return Reduction(ρ.top_complex, ρ.bottom_complex, ρ.f, ρ.g, ρ.h, "vf($(C.name))", (:vector_field_reduction, ρ.origin[2], pairs, dropped))
end
