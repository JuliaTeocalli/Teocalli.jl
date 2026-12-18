# SPDX-License-Identifier: GPL-3.0-or-later
# The Smith isomorphism of a chain complex and the minimal reduction C => M, M = sum Z[n] + sum (Z --m--> Z), m >= 2.
# Method: Smith normal form with transforms degree by degree, on d_n restricted to the cycles Z_{n-1};
# ref: Cohen, A Course in Computational Algebraic Number Theory, 2.4 (Smith form with transforms); the decomposition of a complex of
# free abelian groups into elementary complexes: Hatcher, Algebraic Topology, Section 3.A (the proof of the universal coefficient
# theorem). The isomorphism of complexes is kept, as a reduction with h = 0; `kill_epi` (KillEpi.jl) uses the same Smith transforms
# for one matrix.
#
# For C with generators in degrees 0..N, bases are chosen bottom-up, C_k = W_k + Z_k (W_k: a complement of the cycles Z_k = ker d_k,
# of rank r_k = rank d_k; the new basis lists W_k first). With P_k the matrix of the new basis in the old one and Q_k = P_k^-1:
#   A_n = rows of Q_{n-1} d_n belonging to Z_{n-1}      (the rows of W_{n-1} are zero: d_n lands in the cycles),
#   U A_n V = S_n (Smith form), then Z_{n-1} gets the basis changed by U^-1 (P_{n-1}: Z columns times U^-1, Q_{n-1}: Z rows
#   premultiplied by U) and C_n the basis V (its first r_n columns span W_n, the others the cycles Z_n).
# In the new bases d_n maps the i-th element of W_n to S_n[i, i] times the i-th element of Z_{n-1}. g takes the new basis to the
# old one (columns of P), f is Q, h = 0: an isomorphism of complexes, f g = g f = 1.

"""
    smith_reduction(C, N) -> Reduction

The isomorphism `C => M` (h = 0) onto the complex `M` with the same ranks whose differentials are the diagonal blocks ``S_{n}`` described
in the header of this file: row ``r_{n-1} + i``, column `i`, entry `S_n[i, i] > 0`. `C` is effective with generators in degrees `0..N`.

**Method.** Smith normal form with transforms, degree by degree.

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
function smith_reduction(C::ChainComplex, N::Integer)
    N = Int(N)
    N >= 0 || throw(ArgumentError("smith_reduction: N = $N < 0"))
    is_effective(C) || throw(ArgumentError("smith_reduction: $(C.name) is not effective"))
    N <= C.maxdeg || throw(ArgumentError("smith_reduction: N = $N is above the maximum degree $(C.maxdeg) of $(C.name)"))
    (N + 1 <= C.maxdeg && generator_count(C, N + 1) != 0) && throw(ArgumentError("smith_reduction: $(C.name) has generators above degree $N"))
    ng = Int[generator_count(C, k) for k in 0:N]
    Z = Nemo.ZZ
    P = Vector{Any}(undef, N + 1); Q = Vector{Any}(undef, N + 1)
    P[1] = Nemo.identity_matrix(Z, ng[1]); Q[1] = Nemo.identity_matrix(Z, ng[1])
    rk = zeros(Int, N + 2)                                 # rk[k + 1] = rank d_k; d_0 = 0, d_{N+1} = 0
    diag = [Int[] for _ in 0:N + 1]                        # diag[n + 1] = the entries of S_n
    for n in 1:N
        Dd = dense_zz(dmatrix(C, n))
        coords = ng[n] == 0 || ng[n + 1] == 0 ? Nemo.zero_matrix(Z, ng[n], ng[n + 1]) : Q[n] * Dd
        rprev = rk[n]
        for i in 1:rprev, j in 1:ng[n + 1]
            iszero(coords[i, j]) || error("smith_reduction: d_$n does not land in the cycles of degree $(n - 1) (internal error)")
        end
        nz = ng[n] - rprev
        if nz == 0 || ng[n + 1] == 0
            P[n + 1] = Nemo.identity_matrix(Z, ng[n + 1]); Q[n + 1] = Nemo.identity_matrix(Z, ng[n + 1])
            continue
        end
        A = coords[rprev + 1:ng[n], 1:ng[n + 1]]
        S, U, V = Nemo.snf_with_transform(A)
        ds = Int[zz_to_int(S[i, i]) for i in 1:min(nz, ng[n + 1])]
        r = count(!iszero, ds)
        all(>(0), ds[1:r]) && all(iszero, ds[r + 1:end]) || error("smith_reduction: unexpected Smith form (internal error)")
        rk[n + 1] = r
        diag[n + 1] = ds[1:r]
        Uinv = Nemo.inv(U)
        Pz = P[n][1:ng[n], rprev + 1:ng[n]] * Uinv
        P[n] = rprev == 0 ? Pz : Nemo.hcat(P[n][1:ng[n], 1:rprev], Pz)
        Qz = U * Q[n][rprev + 1:ng[n], 1:ng[n]]
        Q[n] = rprev == 0 ? Qz : Nemo.vcat(Q[n][1:rprev, 1:ng[n]], Qz)
        P[n + 1] = V; Q[n + 1] = Nemo.inv(V)
    end
    mats = SparseMatrixCSC{Int,Int}[]
    for n in 1:N
        I = Int[]; J = Int[]; Vv = Int[]
        for (i, s) in enumerate(diag[n + 1])
            push!(I, rk[n] + i); push!(J, i); push!(Vv, s)
        end
        push!(mats, sparse(I, J, Vv, ng[n], ng[n + 1]))
    end
    M = complex_from_matrices(ng, mats; name = C.name * "/smith")
    function table(Mx, k, bycol)
        T = Int[zz_to_int(Mx[i, j]) for i in 1:Nemo.nrows(Mx), j in 1:Nemo.ncols(Mx)]
        return Combination[(col = bycol ? T[:, j] : T[j, :]; nzr = findall(!iszero, col); Combination(k, Int32.(nzr), col[nzr])) for j in 1:(bycol ? size(T, 2) : size(T, 1))]
    end
    Ftab = [table(Q[k + 1], k, true) for k in 0:N]            # f(old generator x) = column x of Q
    Gtab = [table(P[k + 1], k, true) for k in 0:N]            # g(new generator j) = column j of P
    f = build_morphism(C, M, 0, (n, id) -> Ftab[n + 1][id]; strategy = :generator, name = "f", origin = (:smith_reduction_f,))
    g = build_morphism(M, C, 0, (n, id) -> Gtab[n + 1][id]; strategy = :generator, name = "g", origin = (:smith_reduction_g,))
    return build_reduction(C, M, f, g, zero_morphism(C, C; degree = 1); name = "smith($(C.name))", origin = (:smith_reduction, rk[1:N + 1]))
end

"""
    is_minimal_complex(M, N) -> Bool

Whether every differential of `M` (degrees `1..N`) has at most one entry in each row and each column, all of absolute value >= 2:
`M = sum Z[n] + sum (Z --m--> Z)` with ``m \\ge 2``.
"""
function is_minimal_complex(M::ChainComplex, N::Integer)
    for m in 1:N
        D = dmatrix(M, m)
        all(v -> abs(v) >= 2, nonzeros(D)) || return false
        all(j -> length(nzrange(D, j)) <= 1, 1:size(D, 2)) || return false
        all(i -> count(!iszero, D[i, :]) <= 1, 1:size(D, 1)) || return false
    end
    return true
end

"""
    minimal_homology(M, n) -> AbelianGroup

``H_{n}`` of a minimal complex (see `is_minimal_complex`), read off its differentials: the free rank is the number of generators of
degree `n` that are neither a source nor a target of an entry, the torsion is the entries of ``d_{n+1}``, ascending. The nonzero entries
of one differential must form a divisibility chain; `AbelianGroup` checks it.
"""
function minimal_homology(M::ChainComplex, n::Integer)
    n < 0 && return AbelianGroup(0, Int[])
    d_out = n >= 1 ? nonzeros(dmatrix(M, n)) : Int[]
    d_in = nonzeros(dmatrix(M, n + 1))
    return AbelianGroup(generator_count(M, n) - length(d_out) - length(d_in), sort(abs.(d_in)))
end

"""
    minimal_reduction(C, N) -> Reduction

The reduction `C => M` onto a minimal complex: unit-pivot elimination, the Smith isomorphism, then elimination of the units of the Smith
form, composed. `H_n(C) = minimal_homology(M, n)`.

**Method.** Smith normal form with transforms on the cycles of each degree.

**Reference.** Cohen 2.4 (see the header of this file).
"""
function minimal_reduction(C::ChainComplex, N::Integer)
    ρ1 = elimination_reduction(C, N)
    ρ2 = smith_reduction(ρ1.bottom_complex, N)
    ρ3 = elimination_reduction(ρ2.bottom_complex, N)
    ρ = compose(ρ3, compose(ρ2, ρ1))
    is_minimal_complex(ρ.bottom_complex, N) || error("minimal_reduction: the result is not a minimal complex (internal error)")
    return ρ
end
