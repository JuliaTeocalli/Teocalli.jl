# SPDX-License-Identifier: GPL-3.0-or-later
# Unit-pivot elimination of a whole effective chain complex as a reduction C => C_red, with f, g, h kept explicitly.
# Method: Gaussian elimination of chain complexes; ref: Kaczynski-Mrozek-Slusarek, "Homology computation by reduction of chain
# complexes", Computers & Mathematics with Applications 35 (1998); Bar-Natan, "Fast Khovanov homology computations", J. Knot
# Theory Ramif. 16 (2007), Section 4.1. The reduction it returns is an ordinary reduction in the sense of Reductions.jl, and the
# steps are composed as reductions are composed (`compose` of two reductions).
#
# One step. Let d b = eps a + gamma with eps = +-1, a in C_k, b in C_{k+1}, gamma without a. Write C_{k+1} = <b> + P, C_k = <a> + Q,
# d p = beta(p) a + delta(p) (p in P, delta(p) in Q). The reduced complex drops a and b, with d'(p) = delta(p) - eps beta(p) gamma
# (the Schur complement), and the reduction C => C' is
#     f(a) = -eps gamma, f(b) = 0, f = 1 on the other generators,
#     g(p) = p - eps beta(p) b for p in P, g = 1 on the other generators,
#     h(a) = eps b, h = 0 on the other generators.
# (g f + d h + h d = 1 on a, b, p, q is checked by hand in the comments of the tests; fg = 1, fh = hg = hh = 0 are immediate.)
# Steps are composed top-first: with F, G, H the composite so far and (f_s, g_s, h_s) the new step,
#     F <- f_s F,  G <- G g_s,  H <- H + G h_s F = H + eps (G b) (row a of F)     (G taken before its update).
# Pivots are chosen by least Markowitz cost (rows - 1) * (columns - 1) over every differential at once, ties by (column, row,
# degree), costs re-evaluated lazily, exactly as in `eliminate!` (Elimination.jl).
#
# Limits: the complex must be effective, with generators only in degrees 0..N; coefficients are checked Ints.

const SVec = Dict{Int32,Int}

# x <- x + c y, dropping zero entries (checked arithmetic)
function svec_axpy!(x::SVec, c::Int, y::SVec)
    c == 0 && return x
    for (k, v) in y
        nv = checked_add(get(x, k, 0), checked_mul(c, v))
        if nv == 0
            delete!(x, k)
        else
            x[k] = nv
        end
    end
    return x
end

function sparse_vector_combination(degree::Integer, v::SVec)
    ks = sort!(collect(keys(v)))
    return Combination(Int(degree), ks, Int[v[k] for k in ks])
end

"""
    elimination_reduction(C, N) -> Reduction

The reduction `C => C_red` obtained by eliminating unit pivots of the differentials of the effective complex `C` (generators in
degrees `0..N` only) until no differential of `C_red` has an entry +-1. `C_red` is an effective complex whose generators are the
survivors, renumbered in order; `origin = (:elimination_reduction, kept)` with `kept[n+1]` the original ids of the survivors of degree
`n`. f, g, h are explicit sparse tables (`:generator` morphisms).

With `pivots = [(m, a, b), ...]` (`a` a generator of degree `m - 1`, `b` of degree `m`) exactly these pairs are eliminated, in this order,
and each must be a unit entry when reached (`ArgumentError` otherwise): the elimination of a discrete vector field (VectorFields.jl).

**Method.** Gaussian elimination of chain complexes.

**Reference.** Kaczynski-Mrozek-Slusarek 1998; Bar-Natan 2007, Section 4.1.
"""
function elimination_reduction(C::ChainComplex, N::Integer; pivots::Union{Nothing,AbstractVector{<:Tuple{Int,Int,Int}}} = nothing)
    N = Int(N)
    N >= 0 || throw(ArgumentError("elimination_reduction: N = $N < 0"))
    is_effective(C) || throw(ArgumentError("elimination_reduction: $(C.name) is not effective"))
    N <= C.maxdeg || throw(ArgumentError("elimination_reduction: N = $N is above the maximum degree $(C.maxdeg) of $(C.name)"))
    (N + 1 <= C.maxdeg && generator_count(C, N + 1) != 0) && throw(ArgumentError("elimination_reduction: $(C.name) has generators above degree $N"))
    ng = Int[generator_count(C, k) for k in 0:N]
    D = SparseMatrix{Int}[SparseMatrix{Int}(dmatrix(C, m)) for m in 1:N]
    Frows = [SVec[SVec(Int32(i) => 1) for i in 1:ng[k + 1]] for k in 0:N]
    Gcols = [SVec[SVec(Int32(i) => 1) for i in 1:ng[k + 1]] for k in 0:N]
    Hcols = [SVec[SVec() for _ in 1:ng[k + 1]] for k in 0:N]
    alive = [trues(ng[k + 1]) for k in 0:N]

    heap = NTuple{4,Int}[]
    cost(m, i, j) = (length(D[m].rc[i]) - 1) * (length(D[m].cr[j]) - 1)
    function push_units!(m, j)
        M = D[m]
        for (i, v) in zip(M.cr[j], M.cv[j])
            abs(v) == 1 && heap_push!(heap, (cost(m, i, j), Int(j), Int(i), m))
        end
    end
    track = pivots === nothing
    if track
        for m in 1:N, j in eachindex(D[m].cr)
            push_units!(m, j)
        end
    end
    function step!(m, a, b, eps)
        M = D[m]
        k = m - 1
        gids = Int32[r for r in M.cr[b] if r != a]
        gvals = Int[getentry(M, r, b) for r in gids]
        rowp = sort!(Int32[p for p in M.rc[a] if p != b])
        betas = Int[getentry(M, a, p) for p in rowp]
        # H += eps (G b) (row a of F)
        for (x, fx) in Frows[k + 1][a]
            svec_axpy!(Hcols[k + 1][x], checked_mul(eps, fx), Gcols[m + 1][b])
        end
        # F <- f_s F: row r += -eps gamma_r row a, rows a and b dropped
        for (r, v) in zip(gids, gvals)
            svec_axpy!(Frows[k + 1][r], checked_neg(checked_mul(eps, v)), Frows[k + 1][a])
        end
        empty!(Frows[k + 1][a]); empty!(Frows[m + 1][b])
        # G <- G g_s: column p += -eps beta(p) column b, columns a and b dropped
        for (p, bp) in zip(rowp, betas)
            svec_axpy!(Gcols[m + 1][p], checked_neg(checked_mul(eps, bp)), Gcols[m + 1][b])
        end
        empty!(Gcols[m + 1][b]); empty!(Gcols[k + 1][a])
        # the differentials: Schur complement in D_m, then drop column b, row a; row b of D_{m+1}; column a of D_{m-1}
        for (p, bp) in zip(rowp, betas)
            axpy_col!(M, p, checked_neg(checked_mul(eps, bp)), b)
        end
        touched = m + 1 <= N ? collect(Int32, D[m + 1].rc[b]) : Int32[]
        delete_col!(M, b); delete_row!(M, a)
        m + 1 <= N && delete_row!(D[m + 1], b)
        m >= 2 && delete_col!(D[m - 1], a)
        alive[k + 1][a] = false; alive[m + 1][b] = false
        if track
            for p in rowp
                push_units!(m, p)
            end
            for q in touched
                push_units!(m + 1, q)
            end
        end
    end
    if track
        while !isempty(heap)
            (c, b, a, m) = heap_pop!(heap)
            eps = getentry(D[m], a, b)
            abs(eps) == 1 || continue
            c2 = cost(m, a, b)
            if c2 > c
                heap_push!(heap, (c2, b, a, m)); continue
            end
            step!(m, a, b, eps)
        end
    else
        for (m, a, b) in pivots
            1 <= m <= N || throw(ArgumentError("elimination_reduction: pivot degree $m is not in 1..$N"))
            eps = getentry(D[m], a, b)
            abs(eps) == 1 || throw(ArgumentError("elimination_reduction: the pivot ($a in degree $(m - 1), $b in degree $m) is not a unit when reached (entry $eps)"))
            step!(m, a, b, eps)
        end
    end

    kept = [Int32.(findall(alive[k + 1])) for k in 0:N]
    newid = [zeros(Int32, ng[k + 1]) for k in 0:N]
    for k in 0:N, (jn, j) in enumerate(kept[k + 1])
        newid[k + 1][j] = jn
    end
    dims = [length(kept[k + 1]) for k in 0:N]
    mats = SparseMatrixCSC{Int,Int}[]
    for m in 1:N
        I = Int[]; J = Int[]; V = Int[]
        for (jn, j) in enumerate(kept[m + 1])
            for (i, v) in zip(D[m].cr[j], D[m].cv[j])
                alive[m][i] || error("elimination_reduction: entry in a dead row $i of degree $(m - 1) (internal error)")
                push!(I, newid[m][i]); push!(J, jn); push!(V, v)
            end
        end
        push!(mats, sparse(I, J, V, dims[m], dims[m + 1]))
    end
    small = complex_from_matrices(dims, mats; name = C.name * "/elim")

    Ftab = Vector{Vector{Combination}}(undef, N + 1); Gtab = similar(Ftab); Htab = similar(Ftab)
    for k in 0:N
        cols = [SVec() for _ in 1:ng[k + 1]]
        for r in kept[k + 1], (x, v) in Frows[k + 1][r]
            cols[x][newid[k + 1][r]] = v
        end
        Ftab[k + 1] = Combination[sparse_vector_combination(k, v) for v in cols]
        Gtab[k + 1] = Combination[sparse_vector_combination(k, Gcols[k + 1][j]) for j in kept[k + 1]]
        Htab[k + 1] = Combination[sparse_vector_combination(k + 1, v) for v in Hcols[k + 1]]
    end
    f = build_morphism(C, small, 0, (n, id) -> Ftab[n + 1][id]; strategy = :generator, name = "f", origin = (:elimination_reduction_f,))
    g = build_morphism(small, C, 0, (n, id) -> Gtab[n + 1][id]; strategy = :generator, name = "g", origin = (:elimination_reduction_g,))
    h = build_morphism(C, C, 1, (n, id) -> Htab[n + 1][id]; strategy = :generator, name = "h", origin = (:elimination_reduction_h,))
    return build_reduction(C, small, f, g, h; name = "elim($(C.name))", origin = (:elimination_reduction, kept))
end
