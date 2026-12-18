# SPDX-License-Identifier: GPL-3.0-or-later
# The action of the deck group G on H_*(X~; Q) of a universal cover, from the simplicial chains of the cover. A check, never a result.
# Method: traces of a permutation action on the cycles and boundaries of a chain complex, by exact linear algebra modulo two large primes.
#
# A deck transformation t maps the vertex (v, c) to (v, c.d) and so keeps the order of the vertices of every simplex: it permutes the oriented simplices without signs.
# C_i = Z_i + (C_i / Z_i) and C_i / Z_i = B_{i-1} (by the boundary map, which commutes with t), so
#   tr(t | H_i) = tr(t | C_i) - tr(t | B_{i-1}) - tr(t | B_i),
# where tr(t | C_i) is the number of simplices fixed by t and tr(t | B_i) is computed in the basis of the columns of the boundary matrix that are independent
# (the pivot columns J of the reduced matrix): t sends the basis element d e_j to d e_{t j}, whose coordinates are found with a left inverse of the matrix of the basis.
# The Lefschetz number is L(t) = sum (-1)^i tr(t | H_i) = sum (-1)^i tr(t | C_i) (Hopf trace formula). The traces are integers of absolute value at most the dimension,
# recovered from the residue modulo each prime; two primes must agree. (Modulo a prime p the rank of a boundary matrix can drop only if p divides a torsion coefficient of
# the cover; with primes near 2^31 and the sizes allowed here this does not occur, and a drop would show as a disagreement between the primes or with the homology.)

"""
    DeckActionCheck

The result of `deck_action_check`. `checked` is false when the cover has more simplices than `max_simplices` (then `reason` says so and `ok` is true: nothing was refuted).
`traces[t][i + 1]` is `tr(t | H_i(X~; Q))` for the `t`-th deck transformation (the first is the identity), `invariant_ranks[i + 1]` is `(1/N) sum_t tr(t | H_i)`, the rank
of the invariants, which must equal `base_betti[i + 1]` (the rank of ``H_{i}(X;\\, \\mathbb{Q})`` by `space_homology`); `cover_betti` is the rank of ``H_{i}(X~;\\, \\mathbb{Q})`` by `space_homology` and must equal
the traces of the identity. `lefschetz[t]` is `L(t)`, which must vanish for `t` other than the identity (`fixed_simplices` counts the simplices fixed by a `t` other than the identity, none).
"""
struct DeckActionCheck
    ok::Bool
    checked::Bool
    reason::String
    order::Int
    primes::Vector{Int}
    cover_betti::Vector{Int}
    base_betti::Vector{Int}
    invariant_ranks::Vector{Int}
    traces::Vector{Vector{Int}}
    lefschetz::Vector{Int}
    fixed_simplices::Int
    failures::Vector{String}
end

# Gauss-Jordan elimination of the rows of A modulo p over the first `ncols` columns; returns the pivot columns (in the order of the pivot rows)
function dk_rref!(A::Matrix{Int}, p::Int, ncols::Int)
    m = size(A, 1); n = size(A, 2)
    row = 1; piv = Int[]
    for col in 1:ncols
        row > m && break
        r = 0
        for i in row:m
            A[i, col] != 0 && (r = i; break)
        end
        r == 0 && continue
        if r != row
            for j in 1:n
                A[row, j], A[r, j] = A[r, j], A[row, j]
            end
        end
        iv = invmod(A[row, col], p)
        for j in 1:n
            A[row, j] = A[row, j] * iv % p
        end
        for i in 1:m
            i == row && continue
            f = A[i, col]
            f == 0 && continue
            for j in 1:n
                A[i, j] = (A[i, j] - f * A[row, j]) % p
                A[i, j] < 0 && (A[i, j] += p)
            end
        end
        push!(piv, col); row += 1
    end
    return piv
end

# the simplices of every dimension of the complex spanned by `facets`, sorted, and the index of each; the boundary of each simplex as (face index, sign)
function dk_complex(facets)
    top = maximum(length, facets) - 1
    sets = [Set{Vector{Int}}() for _ in 0:top]
    for f in facets
        n = length(f)
        for mask in 1:(1 << n) - 1
            s = Int[f[i] for i in 1:n if (mask >> (i - 1)) & 1 == 1]
            push!(sets[length(s)], s)
        end
    end
    simplices = [sort!(collect(s)) for s in sets]
    index = [Dict(s => k for (k, s) in enumerate(simplices[d])) for d in 1:top + 1]
    bdry = Vector{Vector{Vector{Tuple{Int,Int}}}}(undef, top + 1)       # bdry[d + 1][j] for the d-simplex j
    bdry[1] = [Tuple{Int,Int}[] for _ in simplices[1]]
    for d in 1:top
        bdry[d + 1] = [[(index[d][s[[1:k - 1; k + 1:end]]], isodd(k) ? 1 : -1) for k in eachindex(s)] for s in simplices[d + 1]]
    end
    return simplices, index, bdry
end

"""
    deck_action_check(U::UniversalCover; max_simplices = 2500, primes = (2147483647, 2147483629)) -> DeckActionCheck

Check, for a cover with `status` `:finite` or `:trivial`, that
- no simplex is fixed by a deck transformation other than the identity, so the Lefschetz number ``L(t) = \\sum_{i} (-1)^{i} \\operatorname{tr}(t \\mid H_{i}(\\tilde{X}; \\mathbb{Q}))`` of each such ``t`` is 0 (Hopf trace formula);
- the traces of `t` on ``H_{i}(X~;\\, \\mathbb{Q})``, computed on the simplicial chains, give for the identity the ranks of `space_homology` of the cover, and
- `(1/|G|) sum_t tr(t | H_i)`, the rank of the invariants `H_i(X~; Q)^G`, equals the rank of ``H_{i}(X;\\, \\mathbb{Q})`` by `space_homology` of the complex (transfer).
It costs dense modular linear algebra, so it is skipped (`checked = false`) when the cover has more than `max_simplices` simplices.

**Method.** Traces of the deck group on cycles and boundaries of the simplicial chain complex, mod two primes.

**Reference.** Hatcher, Algebraic Topology, Section 2.C (the transfer, ``H_{*}(X; \\mathbb{Q}) \\cong H_{*}(\\tilde{X}; \\mathbb{Q})^{G}``; the Lefschetz fixed point theorem and the Hopf trace formula).
"""
function deck_action_check(U::UniversalCover; max_simplices::Integer = 2500, primes = (2147483647, 2147483629))
    U.status in (:finite, :trivial) || throw(ArgumentError("deck_action_check: the cover has status $(U.status)"))
    N = U.order
    nsimp = N * simplex_count(U.facets)
    nsimp > max_simplices && return DeckActionCheck(true, false, "the cover has $nsimp simplices, more than max_simplices = $max_simplices", N, collect(Int, primes), Int[], Int[], Int[], Vector{Int}[], Int[], 0, String[])
    simplices, index, bdry = dk_complex(U.cover_facets)
    top = length(simplices) - 1
    deck = deck_transformations(U)
    # t acts on the d-simplices as a permutation of their indices
    act = [[[index[d + 1][sort!(Int[t[v] for v in s])] for s in simplices[d + 1]] for d in 0:top] for t in deck]
    fixed = sum(count(j -> a[d + 1][j] == j, eachindex(a[d + 1])) for (ti, a) in enumerate(act) if ti > 1 for d in 0:top; init = 0)
    failures = String[]
    fixed == 0 || push!(failures, "$fixed simplices are fixed by a deck transformation other than the identity")
    per_prime = Vector{Vector{Vector{Int}}}()           # per prime: traces[t][i + 1]
    for p in primes
        trB = [zeros(Int, N) for _ in 0:top]            # trB[i + 1][t] = tr(t | B_i) mod p, B_i the image of the boundary of the (i + 1)-chains
        for i in 0:top - 1
            R = length(simplices[i + 1]); C = length(simplices[i + 2])
            D = zeros(Int, R, C)
            for (j, fs) in enumerate(bdry[i + 2]), (r, sg) in fs
                D[r, j] = sg > 0 ? 1 : p - 1
            end
            J = dk_rref!(copy(D), p, C)
            rho = length(J)
            rho == 0 && continue
            aug = zeros(Int, rho, R + rho)
            for (jj, j) in enumerate(J), r in 1:R
                aug[jj, r] = D[r, j]
            end
            for k in 1:rho
                aug[k, R + k] = 1
            end
            S = dk_rref!(aug, p, R)
            length(S) == rho || error("deck_action_check: the independent columns of the boundary matrix are not independent modulo $p")
            rowtoS = zeros(Int, R)
            for (s, r) in enumerate(S)
                rowtoS[r] = s
            end
            for (ti, a) in enumerate(act)
                tr = 0
                for (jj, j) in enumerate(J), (r, sg) in bdry[i + 2][a[i + 2][j]]
                    s = rowtoS[r]
                    s == 0 && continue
                    tr += sg * aug[s, R + jj]
                end
                trB[i + 1][ti] = mod(tr, p)
            end
        end
        centered(x) = x > p ÷ 2 ? x - p : x
        trs = [[centered(mod(count(j -> act[ti][i + 1][j] == j, eachindex(simplices[i + 1])) - (i >= 1 ? trB[i][ti] : 0) - (i < top ? trB[i + 1][ti] : 0), p)) for i in 0:top] for ti in 1:N]
        push!(per_prime, trs)
    end
    traces = per_prime[1]
    all(==(traces), per_prime) || push!(failures, "the traces modulo the primes $(primes) differ")
    lef = [sum((-1)^i * traces[ti][i + 1] for i in 0:top) for ti in 1:N]
    chain_lef = [sum((-1)^i * count(j -> act[ti][i + 1][j] == j, eachindex(simplices[i + 1])) for i in 0:top) for ti in 1:N]
    lef == chain_lef || push!(failures, "the Lefschetz numbers from the traces on H_i differ from the Hopf trace on the chains")
    all(==(0), lef[2:end]) || push!(failures, "a Lefschetz number of a deck transformation other than the identity is not 0: $(lef[2:end])")
    inv = [sum(traces[ti][i + 1] for ti in 1:N) for i in 0:top]
    all(x -> x % N == 0, inv) || push!(failures, "the sum of the traces over the group is not divisible by $N: $inv")
    invariant = [x ÷ N for x in inv]
    base_top = maximum(length, U.facets) - 1
    HB = space_homology(facet_space(U.facets), base_top)
    HC = space_homology(facet_space(U.cover_facets), top)
    base_betti = [HB[i + 1].free_rank for i in 0:base_top]
    cover_betti = [HC[i + 1].free_rank for i in 0:top]
    base_top == top || push!(failures, "the cover and the complex have different dimensions")
    traces[1] == cover_betti || push!(failures, "the traces of the identity $(traces[1]) differ from the ranks of H_*(cover; Q) $(cover_betti)")
    invariant == base_betti || push!(failures, "the ranks of the invariants $invariant differ from the ranks of H_*(X; Q) $base_betti")
    return DeckActionCheck(isempty(failures), true, "", N, collect(Int, primes), cover_betti, base_betti, invariant, traces, lef, fixed, failures)
end

function Base.show(io::IO, ::MIME"text/plain", c::DeckActionCheck)
    if !c.checked
        print(io, "deck action: not checked (", c.reason, ")")
        return
    end
    print(io, "deck action on H_*(cover; Q), group of order ", c.order, ": ", c.ok ? "ok" : "FAILED (" * join(c.failures, "; ") * ")", "\n  ranks of H_*(cover) ", c.cover_betti,
          ", invariants ", c.invariant_ranks, ", ranks of H_*(X) ", c.base_betti, "; Lefschetz numbers ", c.lefschetz)
end
Base.show(io::IO, c::DeckActionCheck) = print(io, "DeckActionCheck(", c.checked ? (c.ok ? "ok" : "failed") : "skipped", ", order ", c.order, ")")
