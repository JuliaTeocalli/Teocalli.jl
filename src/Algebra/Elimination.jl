# SPDX-License-Identifier: GPL-3.0-or-later
# Unit-pivot elimination for the three-term complex C_{n+1} --B--> C_n --A--> C_{n-1} (A = d_n, B = d_{n+1}).
# Method: Gaussian elimination of chain complexes (a +-1 entry of a differential pairs two generators of adjacent degrees; the
# Schur complement replaces the differential; the pair disappears and the complex stays chain homotopy equivalent);
# ref: Kaczynski-Mrozek-Slusarek, "Homology computation by reduction of chain complexes", Computers & Mathematics with
# Applications 35 (1998); Bar-Natan, "Fast Khovanov homology computations", J. Knot Theory Ramif. 16 (2007), Section 4.1.
# Homology is computed by this elimination followed by a Smith normal form of the dense remainder only (Homology.jl).
#
# For a pair (b -> a) with eps = d[a, b] = +-1, C = <b> + P, C' = <a> + Q, d(b) = eps a + gamma, d(p) = beta(p) a + delta(p):
#   reduced differential d'(p) = delta(p) - eps beta(p) gamma;
#   g: C' -> C is g(p) = p - eps beta(p) b on the source side and the inclusion on the target side;
#   f: C -> C' is f(b) = 0 on the source side and f(a) = -eps gamma on the target side.
# So with the pair (a -> c) of A (a in C_n the 'b', c in C_{n-1} the 'a'), the lift of a cycle is z -> z - eps (row c of A . z) a,
# and the generator a gets cocycle value 0; with the pair (b -> a) of B (a in C_n), the lift of a cycle is the inclusion, and
# the cocycle value of a is -eps (gamma . cocycle) with gamma = column b of B without the entry at a. Only degree n is
# followed: the lower part of the complex below C_{n-1} and the upper part above C_{n+1} are not needed for H_n.

# Checked arithmetic in the width T (Int, Int128 or BigInt) is `cadd`, `cmul`, `cneg` of Coefficients.jl; an overflow is an `OverflowError`, which `widen_retry` answers with the next width.

"""
    SparseMatrix{T}

A sparse integer matrix stored by columns (`cr[j]` sorted row indices, `cv[j]` values of the width `T`: Int, Int128 or BigInt) with, for every row, the set of columns
having an entry there (`rc[i]`). Deleted rows and columns are emptied. `SparseMatrix(S)` is `SparseMatrix{Int}(S)`.
"""
mutable struct SparseMatrix{T<:Integer}
    cr::Vector{Vector{Int32}}
    cv::Vector{Vector{T}}
    rc::Vector{Set{Int32}}
end

function SparseMatrix{T}(S::SparseMatrixCSC{<:Integer,<:Integer}) where {T<:Integer}
    m, n = size(S)
    cr = Vector{Vector{Int32}}(undef, n); cv = Vector{Vector{T}}(undef, n)
    rc = [Set{Int32}() for _ in 1:m]
    for j in 1:n
        rng = nzrange(S, j)
        cr[j] = Int32[rowvals(S)[k] for k in rng]
        cv[j] = T[nonzeros(S)[k] for k in rng]
        for i in cr[j]
            push!(rc[i], Int32(j))
        end
    end
    return SparseMatrix{T}(cr, cv, rc)
end
SparseMatrix(S::SparseMatrixCSC{<:Integer,<:Integer}) = SparseMatrix{Int}(S)

function getentry(M::SparseMatrix{T}, i::Integer, j::Integer) where {T}
    r = M.cr[j]
    k = searchsortedfirst(r, Int32(i))
    return k <= length(r) && r[k] == i ? M.cv[j][k] : zero(T)
end

# col_j <- col_j + s * col_k, keeping the row index in step
function axpy_col!(M::SparseMatrix{T}, j::Integer, s::T, k::Integer) where {T}
    iszero(s) && return M
    rj, vj = M.cr[j], M.cv[j]
    rk, vk = M.cr[k], M.cv[k]
    nr = Int32[]; nv = T[]
    sizehint!(nr, length(rj) + length(rk)); sizehint!(nv, length(rj) + length(rk))
    a = b = 1
    while a <= length(rj) || b <= length(rk)
        if b > length(rk) || (a <= length(rj) && rj[a] < rk[b])
            push!(nr, rj[a]); push!(nv, vj[a]); a += 1
        elseif a > length(rj) || rk[b] < rj[a]
            i = rk[b]
            push!(nr, i); push!(nv, cmul(s, vk[b])); push!(M.rc[i], Int32(j)); b += 1
        else
            i = rj[a]
            v = cadd(vj[a], cmul(s, vk[b]))
            if iszero(v)
                delete!(M.rc[i], Int32(j))
            else
                push!(nr, i); push!(nv, v)
            end
            a += 1; b += 1
        end
    end
    M.cr[j] = nr; M.cv[j] = nv
    return M
end

function delete_col!(M::SparseMatrix{T}, j::Integer) where {T}
    for i in M.cr[j]
        delete!(M.rc[i], Int32(j))
    end
    M.cr[j] = Int32[]; M.cv[j] = T[]
    return M
end

function delete_row!(M::SparseMatrix, i::Integer)
    for j in M.rc[i]
        r = M.cr[j]
        k = searchsortedfirst(r, Int32(i))
        deleteat!(r, k); deleteat!(M.cv[j], k)
    end
    empty!(M.rc[i])
    return M
end

# a minimal binary heap of integer keys (Base has no public heap)
function heap_push!(h::Vector{NTuple{4,Int}}, x::NTuple{4,Int})
    push!(h, x)
    i = length(h)
    while i > 1
        p = i >> 1
        h[p] <= x && break
        h[i] = h[p]; i = p
    end
    h[i] = x
    return h
end

function heap_pop!(h::Vector{NTuple{4,Int}})
    top = h[1]
    x = pop!(h)
    n = length(h)
    if n > 0
        i = 1
        while true
            c = 2i
            c > n && break
            c < n && h[c + 1] < h[c] && (c += 1)
            h[c] >= x && break
            h[i] = h[c]; i = c
        end
        h[i] = x
    end
    return top
end

"""
    EliminationStep

One elimination, in order: `isA` (the pair belongs to ``A = d_{n}``, else to ``B = d_{n+1}``), the generator `a` of ``C_{n}`` that left, the
pivot sign `eps`, and a vector (`ids`, `vals`): for an A-pair the row of A at the pivot row, without the pivot; for a B-pair
the pivot column of B, without the pivot.
"""
struct EliminationStep{T<:Integer}
    isA::Bool
    a::Int32
    eps::T
    ids::Vector{Int32}
    vals::Vector{T}
end

"""
    eliminate!(A, B; log = true) -> (alive, steps)

Eliminate unit pivots of `A` (rows ``C_{n-1}``, columns ``C_{n}``) and `B` (rows ``C_{n}``, columns ``C_{n+1}``) until neither has a +-1 entry. The
pivot is the unit entry of least Markowitz cost (row count - 1) * (column count - 1) in either matrix, ties by (column, row,
matrix); costs are re-evaluated lazily when an entry is taken from the heap. Returns the `BitVector` of generators of ``C_{n}`` still
alive and the elimination steps (empty if `log = false`).

**Method.** Gaussian elimination of chain complexes.

**Reference.** Kaczynski-Mrozek-Slusarek 1998; Bar-Natan 2007, Section 4.1.
"""
function eliminate!(A::SparseMatrix{T}, B::SparseMatrix{T}; log::Bool = true) where {T}
    nN = length(A.cr)
    length(B.rc) == nN || throw(DimensionMismatch("A has $nN columns, B has $(length(B.rc)) rows"))
    alive = trues(nN)
    steps = EliminationStep{T}[]
    heap = NTuple{4,Int}[]
    mats = (A, B)
    cost(M, i, j) = (length(M.rc[i]) - 1) * (length(M.cr[j]) - 1)
    function push_units!(kind, j)
        M = mats[kind]
        for (i, v) in zip(M.cr[j], M.cv[j])
            isone(abs(v)) && heap_push!(heap, (cost(M, i, j), Int(j), Int(i), kind))
        end
    end
    for kind in 1:2, j in eachindex(mats[kind].cr)
        push_units!(kind, j)
    end
    while !isempty(heap)
        check_budget("the elimination of unit pivots")
        (c, j, i, kind) = heap_pop!(heap)
        M = mats[kind]
        eps = getentry(M, i, j)
        isone(abs(eps)) || continue
        c2 = cost(M, i, j)
        if c2 > c
            heap_push!(heap, (c2, j, i, kind)); continue
        end
        if kind == 1
            # A-pair: row i of C_{n-1}, column j = generator a of C_n
            row = sort!(Int32[p for p in A.rc[i] if p != j])
            vals = T[getentry(A, i, p) for p in row]
            log && push!(steps, EliminationStep(true, Int32(j), eps, row, vals))
            for (p, v) in zip(row, vals)
                axpy_col!(A, p, cneg(cmul(eps, v)), j)
            end
            touched = collect(Int32, B.rc[j])               # columns of B that lose their entry in row j
            delete_col!(A, j); delete_row!(B, j)
            alive[j] = false
            for p in row
                push_units!(1, p)
            end
            for q in touched
                push_units!(2, q)
            end
        else
            # B-pair: row i = generator a of C_n, column j of C_{n+1}
            gids = Int32[r for r in B.cr[j] if r != i]
            gvals = T[getentry(B, r, j) for r in gids]
            log && push!(steps, EliminationStep(false, Int32(i), eps, gids, gvals))
            others = sort!(Int32[q for q in B.rc[i] if q != j])
            for q in others
                axpy_col!(B, q, cneg(cmul(eps, getentry(B, i, q))), j)
            end
            delete_col!(B, j); delete_col!(A, i)
            alive[i] = false
            for q in others
                push_units!(2, q)
            end
        end
    end
    return alive, steps
end
