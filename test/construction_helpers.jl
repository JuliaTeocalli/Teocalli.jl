# SPDX-License-Identifier: GPL-3.0-or-later
# The helpers of test/construction_checks.jl and test/construction_homotopy.jl: ranks over F_p and Q by dense elimination, the degree-p map,
# the cellular homology of RP^n/RP^m. Included once (both files may run in one process).
using Test
using Teocalli
using Teocalli: Space, SpaceMap, sphere, moore_space, sphere_wedge, real_projective_space, stunted_projective_space, complex_projective_space, em_space, suspension, ∨, ×, cofiber, quotient, skeleton_inclusion, pushout,
    simplicial_map, finite_simplicial_set, FiniteCell, AbstractSimplex, space_homology, homotopy_groups, AbelianGroup, generator_count, differential_of_generator, apply_to_generator, terms,
    simplicial_morphism_chain_map, top_dimension, effective_homology, equivalence_failures

const Zc = AbelianGroup(1, Int[]); const Oc = AbelianGroup(0, Int[]); Zmc(m) = AbelianGroup(0, [m])

# ---- linear algebra over F_p (p prime) and Q, on dense matrices ----
"Rank of an integer matrix over F_p (`p > 0`) or over Q (`p = 0`, exact rationals)."
function frank(M::Matrix{Int}, p::Int)
    A = p == 0 ? Rational{BigInt}.(M) : mod.(M, p)
    r = 0; rows, cols = size(A)
    for c in 1:cols
        piv = findfirst(i -> !iszero(A[i, c]), r + 1:rows)
        piv === nothing && continue
        piv += r
        A[r + 1, :], A[piv, :] = A[piv, :], A[r + 1, :]
        inv = p == 0 ? 1 / A[r + 1, c] : invmod(A[r + 1, c], p)
        for i in 1:rows
            i == r + 1 && continue
            iszero(A[i, c]) && continue
            f = A[i, c] * inv
            A[i, :] = p == 0 ? A[i, :] - f * A[r + 1, :] : mod.(A[i, :] - f * A[r + 1, :], p)
        end
        r += 1
        r == rows && break
    end
    return r
end
"A basis (columns) of the null space of `M` over F_p or Q, as an integer matrix (denominators cleared)."
function fnullspace(M::Matrix{Int}, p::Int)
    rows, cols = size(M)
    A = p == 0 ? Rational{BigInt}.(M) : mod.(M, p)
    pivcols = Int[]; r = 0
    for c in 1:cols
        piv = findfirst(i -> !iszero(A[i, c]), r + 1:rows)
        piv === nothing && continue
        piv += r
        A[r + 1, :], A[piv, :] = A[piv, :], A[r + 1, :]
        inv = p == 0 ? 1 / A[r + 1, c] : invmod(A[r + 1, c], p)
        A[r + 1, :] = p == 0 ? A[r + 1, :] * inv : mod.(A[r + 1, :] * inv, p)
        for i in 1:rows
            (i == r + 1 || iszero(A[i, c])) && continue
            A[i, :] = p == 0 ? A[i, :] - A[i, c] * A[r + 1, :] : mod.(A[i, :] - A[i, c] * A[r + 1, :], p)
        end
        push!(pivcols, c); r += 1
        r == rows && break
    end
    free = setdiff(1:cols, pivcols)
    N = zeros(Int, cols, length(free))
    for (j, fc) in enumerate(free)
        v = p == 0 ? zeros(Rational{BigInt}, cols) : zeros(Int, cols)
        v[fc] = 1
        for (k, pc) in enumerate(pivcols)
            v[pc] = p == 0 ? -A[k, fc] : mod(-A[k, fc], p)
        end
        if p == 0
            l = lcm(denominator.(v)...)
            N[:, j] = Int.(numerator.(v .* l))
        else
            N[:, j] = v
        end
    end
    return N
end
"The matrix of `d: C_n -> C_{n-1}`."
function dmat(C, n)
    r = n >= 1 ? generator_count(C, n - 1) : 0; c = generator_count(C, n)
    M = zeros(Int, r, c)
    n >= 1 && for j in 1:c, (i, v) in terms(differential_of_generator(C, n, j)); M[i, j] += v; end
    return M
end
"The matrix of a chain map `m: C -> D` in degree `n`."
function mmat(m, C, D, n)
    M = zeros(Int, generator_count(D, n), generator_count(C, n))
    for j in 1:generator_count(C, n), (i, v) in terms(apply_to_generator(m, n, j)); M[i, j] += v; end
    return M
end
"dim H_n(C; F)."
hdim(C, n, p) = generator_count(C, n) - frank(dmat(C, n), p) - frank(dmat(C, n + 1), p)
"rank of `f_*: H_n(C; F) -> H_n(D; F)` for the chain map `m` (matrix in degree n, `F` the matrix of f): rank [f(Z_n) | B_n(D)] - rank B_n(D)."
function frank_star(m, C, D, n, p)
    Z = fnullspace(dmat(C, n), p)
    B = dmat(D, n + 1)
    F = mmat(m, C, D, n) * Z
    return frank(hcat(F, B), p) - frank(B, p)
end
reduced_dim(C, n, p) = hdim(C, n, p) - (n == 0 ? 1 : 0)
counts_euler(S) = sum((-1)^d * length(S.set.basis(d)) for d in 0:top_dimension(S.set))

pcircle_(p) = finite_simplicial_set(["v$i" for i in 1:p], [FiniteCell("e$i", 1, [(Int[], "v$(mod1(i + 1, p))"), (Int[], "v$i")]) for i in 1:p]; name = "C$p")
"A map from the `n`-edge circle onto the one-vertex circle of degree `d` (`d` edges onto the 1-simplex, the others degenerate)."
degree_on(n, d; source = Space(pcircle_(n))) = simplicial_map(source, Space(sphere(1)),
                                 vcat([(0, Int32(i)) => AbstractSimplex{Int32}(0, Int32(1)) for i in 1:n], [(1, Int32(i)) => AbstractSimplex{Int32}(i <= d ? 0 : 1, Int32(1)) for i in 1:n]); name = "deg$d")
pis(r) = [d.status === :computed ? d.group : d.status for d in r.degrees]
pig(X, n; kw...) = pis(homotopy_groups(X, n; verbose = false, kw...))

"The homology of RP^n/RP^m from its cellular chain complex: cells e_0 and e_k (m < k <= n), d e_k = 2 e_(k-1) for even k > m + 1, else 0."
function stunted_cellular(n, m, top)
    H = AbelianGroup[]
    for k in 0:top
        k == 0 && (push!(H, Zc); continue)
        (k <= m || k > n) && (push!(H, Oc); continue)
        cycle = isodd(k) || k == m + 1
        boundary_hits = k + 1 <= n && iseven(k + 1)            # d e_(k+1) = 2 e_k (k + 1 > m + 1 holds since k > m)
        push!(H, !cycle ? Oc : boundary_hits ? Zmc(2) : Zc)
    end
    return H
end
