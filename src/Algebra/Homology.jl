# SPDX-License-Identifier: GPL-3.0-or-later
# Integral homology of an effective chain complex, with cycle and cocycle representatives, from the matrices of d_n and d_{n+1}.
#   * unit-pivot elimination (Elimination.jl) first, then Nemo's Smith normal form with transforms (FLINT) on the dense remainder only
#     (Method: Smith normal form with transforms; ref: Cohen, A Course in Computational Algebraic Number Theory, 2.4);
#   * the result is an `AbelianGroup` value, never a printed string;
#   * every summand gets a cycle and a cocycle, as the killing of one homology class at a time in the Whitehead tower needs;
#   * order of summands: torsion ascending, then free.

import Nemo

function zz_to_int(x)
    try
        return Int(x)
    catch e
        e isa InexactError ? throw(OverflowError("integer $x does not fit in Int")) : rethrow()
    end
end

dense_zz(M::AbstractMatrix{Int}) = size(M, 1) == 0 || size(M, 2) == 0 ? Nemo.zero_matrix(Nemo.ZZ, size(M, 1), size(M, 2)) : Nemo.matrix(Nemo.ZZ, M)
dense_zz(M::AbstractMatrix{<:Integer}) = size(M, 1) == 0 || size(M, 2) == 0 ? Nemo.zero_matrix(Nemo.ZZ, size(M, 1), size(M, 2)) : Nemo.matrix(Nemo.ZZ, Matrix{BigInt}(M))
to_ints(M) = Int[zz_to_int(M[i, j]) for i in 1:Nemo.nrows(M), j in 1:Nemo.ncols(M)]

# the entries of a ZZMatrix in the width T of the layer; a value that does not fit is an OverflowError (the caller widens)
zz_to_width(::Type{Int}, x) = zz_to_int(x)
zz_to_width(::Type{BigInt}, x) = BigInt(x)
function zz_to_width(::Type{T}, x) where {T<:Integer}
    b = BigInt(x)
    typemin(T) <= b <= typemax(T) || throw(OverflowError("integer $x does not fit in $T"))
    return T(b)
end
to_width(::Type{T}, M) where {T} = T[zz_to_width(T, M[i, j]) for i in 1:Nemo.nrows(M), j in 1:Nemo.ncols(M)]

"""
    Cocycle

A homomorphism `phi: C_n -> Z/modulus` (`modulus = 0`: to Z), given by its value `vals[id]` on every generator of degree `n`
(torsion values in `0 .. modulus-1`). It vanishes on boundaries (modulo `modulus`) and, applied to a cycle, gives a coordinate of
its class.
"""
struct Cocycle
    degree::Int
    modulus::Int
    vals::Vector{Int}
end

"Value of a cocycle on a combination of its degree (reduced modulo `modulus` if it is non-zero)."
function (phi::Cocycle)(c::Combination)
    c.degree == phi.degree || throw(ArgumentError("cocycle of degree $(phi.degree) applied to a combination of degree $(c.degree)"))
    s = 0
    for (i, k) in terms(c)
        s = checked_add(s, checked_mul(phi.vals[i], k))
    end
    return phi.modulus == 0 ? s : mod(s, phi.modulus)
end

"""
    Homology

`H_degree(C; Z)`: the `group`, and for every summand (torsion ascending, then free) a cycle `cycles[i]` representing a generator
and a `cocycles[i]` reading the i-th coordinate. `moduli[i]` is the order of the summand (0 = free). `remainder` records the
size of the problem left to the dense Smith form: `(gens, rank_A, cols_B)`. `coefficients` is the width the linear algebra ran in: `:Int`, or `:Int128` or `:BigInt` after
an overflow of the narrower one (`widen_retry`; the cycles and cocycles are `Int` in any case).
"""
struct Homology
    degree::Int
    group::AbelianGroup
    moduli::Vector{Int}
    cycles::Vector{Combination}
    cocycles::Vector{Cocycle}
    remainder::NamedTuple{(:gens, :rank_A, :cols_B),Tuple{Int,Int,Int}}
    coefficients::Symbol
end
Homology(degree, group, moduli, cycles, cocycles, remainder) = Homology(degree, group, moduli, cycles, cocycles, remainder, :Int)

"The coordinates of the class of the cycle `x` on the summands of `H` (each reduced modulo the order of its summand)."
cocycle(H::Homology, x::Combination) = Int[phi(x) for phi in H.cocycles]

# the dense remainder of the elimination: matrices over the alive generators of C_n
function dense_remainder(A::SparseMatrix{T}, B::SparseMatrix{T}, alive::BitVector) where {T}
    gens = findall(alive)
    pos = zeros(Int, length(alive)); for (k, g) in enumerate(gens); pos[g] = k; end
    rowsA = [i for i in eachindex(A.rc) if !isempty(A.rc[i])]
    rpos = Dict(i => k for (k, i) in enumerate(rowsA))
    colsB0 = count(j -> !isempty(B.cr[j]), eachindex(B.cr))
    check_dense_bytes(sizeof(T) * length(gens) * (length(rowsA) + colsB0), "the dense remainder of the homology problem")
    Ad = zeros(T, length(rowsA), length(gens))
    for g in gens, (i, v) in zip(A.cr[g], A.cv[g])
        Ad[rpos[Int(i)], pos[g]] = v
    end
    colsB = [j for j in eachindex(B.cr) if !isempty(B.cr[j])]
    Bd = zeros(T, length(gens), length(colsB))
    for (k, j) in enumerate(colsB), (i, v) in zip(B.cr[j], B.cv[j])
        Bd[pos[i], k] = v
    end
    return gens, Ad, Bd
end

# the differentials of the complex (the `Combination` side, in `Int`); they are computed once, outside the retries of the layer
function differentials(C::ChainComplex, n::Integer)
    @check_degree("homology H_$n (it needs the differential of degree $(n + 1))", n + 1, C.maxdeg)
    return dmatrix(C, n), dmatrix(C, n + 1)
end

function prepare(Dn, Dn1, eliminate::Bool, log::Bool, ::Type{T}) where {T}
    inject_check(T)
    A = SparseMatrix{T}(Dn); B = SparseMatrix{T}(Dn1)
    if eliminate
        alive, steps = eliminate!(A, B; log)
    else
        alive, steps = trues(length(A.cr)), EliminationStep{T}[]
    end
    gens, Ad, Bd = dense_remainder(A, B, alive)
    return gens, Ad, Bd, steps
end

"""
    homology_group(C, n; eliminate = true) -> AbelianGroup

``H_{n}(C;\\, \\mathbb{Z})`` of an effective complex. Needs degrees up to `n + 1` (`DegreeTruncationError` if `C.maxdeg < n + 1`). `eliminate =
false` skips the unit-pivot elimination (a dense Smith form of the whole problem; for tests). The linear algebra runs in `Int` and is rerun in `Int128`, then `BigInt`, after an overflow
(`widen_retry`); an invariant factor that does not fit in `Int` is an `OverflowError`.
"""
function homology_group(C::ChainComplex, n::Integer; eliminate::Bool = true)
    n < 0 && return AbelianGroup(0, Int[])
    Dn, Dn1 = differentials(C, n)
    return widen_retry(T -> homology_group_width(Dn, Dn1, n, eliminate, T))
end

function homology_group_width(Dn, Dn1, n::Integer, eliminate::Bool, ::Type{T}) where {T}
    gens, Ad, Bd, _ = prepare(Dn, Dn1, eliminate, false, T)
    m = length(gens)
    m == 0 && return AbelianGroup(0, Int[])
    check_dense_bytes(24 * (size(Ad, 1) * m + m * size(Bd, 2) + m * m), "the Smith form of the remainder (m = $m)")
    rA = size(Ad, 1) == 0 ? 0 : Int(Nemo.rank(dense_zz(Ad)))
    diagB = Int[]
    if size(Bd, 2) > 0
        S = Nemo.snf(dense_zz(Bd))
        for k in 1:min(size(Bd)...)
            d = S[k, k]
            iszero(d) || push!(diagB, narrow_int(abs(BigInt(d)), "an invariant factor of H_$n"))
        end
    end
    return AbelianGroup(m - rA - length(diagB), sort!(filter(>(1), diagB)))
end

"""
    homology(C, n; eliminate = true) -> Homology

``H_{n}(C;\\, \\mathbb{Z})`` with a cycle and a cocycle for every summand. See `Homology`. The linear algebra (the elimination, the dense remainder, the lift of the representatives) runs in `Int` and is
rerun in `Int128`, then `BigInt`, after an overflow (`widen_retry`); `coefficients` of the result says which finished. The differentials are those of `C` in `Int`: an overflow
there is not retried. A representative or an invariant factor that does not fit in `Int` is an `OverflowError`.
"""
function homology(C::ChainComplex, n::Integer; eliminate::Bool = true)
    n < 0 && return Homology(Int(n), AbelianGroup(0, Int[]), Int[], Combination[], Cocycle[], (gens = 0, rank_A = 0, cols_B = 0))
    Dn, Dn1 = differentials(C, n)
    nN = generator_count(C, n)
    return widen_retry(T -> homology_width(Dn, Dn1, nN, n, eliminate, T))
end

function homology_width(Dn, Dn1, nN::Integer, n::Integer, eliminate::Bool, ::Type{T}) where {T}
    gens, Ad, Bd, steps = prepare(Dn, Dn1, eliminate, true, T)
    m = length(gens)
    coeffs = width_name(T)
    empty_h(rA) = Homology(Int(n), AbelianGroup(0, Int[]), Int[], Combination[], Cocycle[], (gens = m, rank_A = rA, cols_B = size(Bd, 2)), coeffs)
    m == 0 && return empty_h(0)

    # kernel of the remainder of A: V from U A V = S, K = last m - r columns of V, P = last rows of V^-1 (P K = 1)
    check_dense_bytes(24 * (m * m + size(Ad, 1) * m + size(Ad, 1)^2 + m * size(Bd, 2)), "the Smith form of the remainder (m = $m)")
    Az = dense_zz(Ad)
    if size(Ad, 1) == 0
        r = 0; V = Nemo.identity_matrix(Nemo.ZZ, m)
    else
        SA, _, V = Nemo.snf_with_transform(Az)
        r = count(k -> !iszero(SA[k, k]), 1:min(size(Ad)...))
    end
    kappa = m - r
    kappa == 0 && return empty_h(r)
    Vi = Nemo.inv(V)
    K = V[:, r + 1:m]
    P = Vi[r + 1:m, :]

    # the classes: Z^kappa / (P B), Smith form X = P B: D = U2 X V2
    X = P * dense_zz(Bd)
    if size(Bd, 2) == 0
        U2 = Nemo.identity_matrix(Nemo.ZZ, kappa)
        Dg = zeros(T, kappa)
    else
        D, U2, _ = Nemo.snf_with_transform(X)
        Dg = T[k <= min(kappa, size(Bd, 2)) ? abs(zz_to_width(T, D[k, k])) : zero(T) for k in 1:kappa]
    end
    summ = [k for k in 1:kappa if Dg[k] != 1]
    moduli = Int[narrow_int(Dg[k], "an invariant factor of H_$n") for k in summ]
    W = K * Nemo.inv(U2)                         # columns: cycles of the remainder, P W = U2^-1
    R = U2 * P                                   # rows: coordinates, R W = 1
    Wi = to_width(T, W); Ri = to_width(T, R)

    cycles = Combination[]; cocycles = Cocycle[]
    for (s, k) in enumerate(summ)
        check_budget("the lift of the representatives of H_$n")
        # cycle: lift through g, undoing the A-pairs in reverse order
        z = zeros(T, nN)
        for (t, g) in enumerate(gens)
            z[g] = Wi[t, k]
        end
        for st in Iterators.reverse(steps)
            st.isA || continue
            dot = zero(T)
            for (p, v) in zip(st.ids, st.vals)
                dot = cadd(dot, cmul(v, z[p]))
            end
            z[st.a] = cneg(cmul(st.eps, dot))
        end
        nz = findall(!iszero, z)
        push!(cycles, Combination(Int(n), Int32.(nz), Int[narrow_int(z[i], "a coefficient of a cycle of H_$n") for i in nz]))

        # cocycle: values on the remainder from R, then on the eliminated generators through f, in reverse order
        d = Dg[k]
        phi = zeros(T, nN)
        for (t, g) in enumerate(gens)
            phi[g] = iszero(d) ? Ri[k, t] : mod(Ri[k, t], d)
        end
        for st in Iterators.reverse(steps)
            st.isA && continue                      # A-pair: the value on the eliminated generator is 0
            dot = zero(T)
            for (q, v) in zip(st.ids, st.vals)
                dot = cadd(dot, cmul(v, phi[q]))
            end
            val = cneg(cmul(st.eps, dot))
            phi[st.a] = iszero(d) ? val : mod(val, d)
        end
        push!(cocycles, Cocycle(Int(n), narrow_int(d, "an invariant factor of H_$n"), Int[narrow_int(x, "a value of a cocycle of H_$n") for x in phi]))
    end
    tors = [d for d in moduli if d != 0]
    return Homology(Int(n), AbelianGroup(count(iszero, moduli), tors), moduli, cycles, cocycles,
                    (gens = m, rank_A = r, cols_B = size(Bd, 2)), coeffs)
end

"""
    cocycle_morphism(H, i, C; z = z_chain_complex()) -> Morphism

The i-th cocycle of `H` as a morphism ``C \\to z`` of degree `-n` (value on a generator of degree `n`: at most one term of `z`, with
the value as its coefficient; zero in every other degree). The shape consumed by the fundamental-cocycle code of the Whitehead tower.
Any summand can be chosen; for a torsion summand the value on a generator is the representative in 0 .. modulus-1, and the value on a
combination is the integer pairing, not reduced.
"""
function cocycle_morphism(H::Homology, i::Integer, C::ChainComplex; z::ChainComplex = z_chain_complex())
    phi = H.cocycles[i]
    n = H.degree
    rule = (m, id) -> m == n ? term_combination(0, 1, phi.vals[id]) : zero_combination(m - n)
    return build_morphism(C, z, -n, rule; strategy = :generator, name = "cocycle $i of H_$n", origin = (:cocycle_morphism, n, Int(i)))
end
