# SPDX-License-Identifier: GPL-3.0-or-later
# Integer lattices (sublattices of Z^m given by generators in the columns of a matrix) for the groups E^r_{p,q} of a spectral sequence.
# Method: Smith normal form with transforms (kernel = last columns of V in U A V = S) and Hermite normal form of the transpose (basis of a span); ref: Cohen, A Course in Computational Algebraic Number Theory, 2.4 and 2.4.2.

import Nemo

"The zero-column / zero-row safe `ZZMatrix` of an integer matrix."
zzmat(M::AbstractMatrix{<:Integer}) = size(M, 1) == 0 || size(M, 2) == 0 ? Nemo.zero_matrix(Nemo.ZZ, size(M, 1), size(M, 2)) :
    eltype(M) === Int ? Nemo.matrix(Nemo.ZZ, Matrix{Int}(M)) : Nemo.matrix(Nemo.ZZ, Matrix{BigInt}(M))

"""
    lat_kernel(A::ZZMatrix) -> ZZMatrix

A basis (columns) of the kernel `{x in Z^n : A x = 0}`, which is a saturated lattice: the last columns of `V` in `U A V = S` (Smith form).
"""
function lat_kernel(A::Nemo.ZZMatrix)
    n = Nemo.ncols(A)
    (Nemo.nrows(A) == 0 || n == 0) && return Nemo.identity_matrix(Nemo.ZZ, n)
    S, _, V = Nemo.snf_with_transform(A)
    r = count(k -> !iszero(S[k, k]), 1:min(Nemo.nrows(A), n))
    return V[:, (r + 1):n]
end

"""
    lat_basis(G::ZZMatrix) -> ZZMatrix

A basis (columns) of the lattice spanned by the columns of `G` (Hermite normal form of the transpose; the zero rows dropped).
"""
function lat_basis(G::Nemo.ZZMatrix)
    m = Nemo.nrows(G)
    Nemo.ncols(G) == 0 && return Nemo.zero_matrix(Nemo.ZZ, m, 0)
    H = Nemo.hnf(transpose(G))
    rows = [i for i in 1:Nemo.nrows(H) if any(j -> !iszero(H[i, j]), 1:m)]
    isempty(rows) && return Nemo.zero_matrix(Nemo.ZZ, m, 0)
    return transpose(H[rows, :])
end

"""
    lat_coords(B::ZZMatrix, X::ZZMatrix) -> Matrix{T}

The coordinates `Y` (`B Y = X`) of the columns of `X` in the basis `B` (columns, independent), in the width `T = COEFFS[]` of the linear-algebra layer (`Int` unless a retry widened it,
Coefficients.jl: a coordinate that does not fit is an `OverflowError`). Throws if a column of `X` is not in the lattice.
"""
function lat_coords(B::Nemo.ZZMatrix, X::Nemo.ZZMatrix)
    k = Nemo.ncols(B); c = Nemo.ncols(X)
    T = COEFFS[]
    inject_check(T)
    (k == 0 || c == 0) && (iszero(X) || throw(ArgumentError("vector outside the zero lattice")); return zeros(T, k, c))
    Q = Nemo.QQ
    Bq = Nemo.change_base_ring(Q, B)
    Y = Nemo.solve(transpose(Bq) * Bq, transpose(Bq) * Nemo.change_base_ring(Q, X); side = :right)
    out = zeros(T, k, c)
    for i in 1:k, j in 1:c
        isone(Nemo.denominator(Y[i, j])) || throw(ArgumentError("vector outside the lattice (non-integral coordinate)"))
        out[i, j] = zz_to_width(T, Nemo.numerator(Y[i, j]))
    end
    Nemo.iszero(B * zzmat(out) - X) || throw(ArgumentError("vector outside the lattice"))
    return out
end

"""
    lat_quotient(N::ZZMatrix, D::ZZMatrix) -> (group::AbelianGroup, basis::ZZMatrix, rels::Matrix{T})

The group `N / D` for lattices spanned by the columns of `N` and `D` (`D` inside `N`): `basis` is a basis of `N`, `rels` the rows of the
relations of `D` in that basis, so the group is `Z^k / rels`.
"""
function lat_quotient(N::Nemo.ZZMatrix, D::Nemo.ZZMatrix)
    B = lat_basis(N)
    k = Nemo.ncols(B)
    R = lat_coords(B, D)                      # k x (generators of D)
    rels = Matrix(transpose(R))
    return abelian_group_from_relations(rels, k), B, rels
end

"""
    lat_solve_columns(A::ZZMatrix, B::ZZMatrix) -> ZZMatrix

An integer solution `Y` of `A Y = B` (one column of `Y` per column of `B`; a particular solution, the free part of the kernel set to zero). Throws if some column of `B` is not in the lattice of the columns of `A`.
"""
function lat_solve_columns(A::Nemo.ZZMatrix, B::Nemo.ZZMatrix)
    m, k = Nemo.nrows(A), Nemo.ncols(A)
    c = Nemo.ncols(B)
    if k == 0 || m == 0
        iszero(B) || throw(ArgumentError("lat_solve_columns: nonzero right-hand side for an empty system"))
        return Nemo.zero_matrix(Nemo.ZZ, k, c)
    end
    S, U, V = Nemo.snf_with_transform(A)               # U A V = S
    Z = U * B
    Yp = Nemo.zero_matrix(Nemo.ZZ, k, c)
    for i in 1:m, j in 1:c
        if i <= min(m, k) && !iszero(S[i, i])
            q, r = Nemo.divrem(Z[i, j], S[i, i])
            iszero(r) || throw(ArgumentError("lat_solve_columns: not solvable over Z"))
            Yp[i, j] = q
        else
            iszero(Z[i, j]) || throw(ArgumentError("lat_solve_columns: not solvable"))
        end
    end
    return V * Yp
end
