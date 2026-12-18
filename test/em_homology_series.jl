# SPDX-License-Identifier: GPL-3.0-or-later
# The Poincare series of H^*(K(pi, n); F_p) from the theorems of Serre (p = 2) and Cartan (p odd), and the mod-p Betti numbers of an integral homology by the universal coefficient theorem.
# This file shares no code with src/: it uses Base only, takes plain integers (a group is a list of cyclic orders, 0 for Z; integral homology is a list of (free rank, torsion) pairs) and never loads Teocalli.
#
# Statement followed (one convention; the others are not mixed in):
#   p = 2:  Serre 1953 (Comment. Math. Helv. 27, 198-232), as stated in Mosher-Tangora, Cohomology Operations and Applications in Homotopy Theory, Chapter 9, Theorems 2, 3, 4, and McCleary, A User's Guide to
#           Spectral Sequences, 2nd ed., Theorem 6.19 (Serre): H^*(K(Z/2^k, n); F_2) is the polynomial algebra on Sq^I iota_n, I = (s_1, ..., s_m) admissible (s_i >= 2 s_{i+1}) of excess
#           e(I) = 2 s_1 - |I| < n (|I| = s_1 + ... + s_m; for k > 1 a last entry s_m = 1 stands for the k-th Bockstein, of degree 1 as well); for K(Z, n), n > 1, also s_m > 1.
#   p odd:  Cartan 1954/55 (Seminaire H. Cartan 7), as stated in McCleary, Theorem 6.19, Definition 6.17: H^*(K(Z/p^k, n); F_p) is the free graded-commutative algebra on St^I iota_n, I = (e_0, s_1, e_1, ..., s_m, e_m)
#           admissible (s_i >= p s_{i+1} + e_i, s_i >= 1, e_j in {0, 1}) with e(I) < n, or e(I) = n and e_0 = 1 (the form (1, s, I') of the text; for n = 1 also I = (1), the class beta iota_1, which the text's
#           own proof uses: H^*(K(Z/p, 1); F_p) = Lambda(iota_1) (x) F_p[beta iota_1]); here |I| = 2 (p - 1) (s_1 + ... + s_m) + e_0 + ... + e_m and
#           e(I) = 2 (s_1 - p s_2) + ... + 2 (s_{m-1} - p s_m) + 2 s_m + e_0 - e_1 - ... - e_m (e(I) = e_0 for m = 0). K(Z, n): in addition e_m = 0. K(Z/p^k, n), k > 1: the same generators and degrees.
#   A generator of degree n + |I| is a polynomial variable if p = 2 or its degree is even, an exterior one if p is odd and its degree is odd.
#   Products (K(A + B, n) = K(A, n) x K(B, n)): the series multiply (Kunneth over a field). A cyclic factor Z/m whose order is prime to p contributes 1 (no mod p cohomology).
# A case that is not implemented is returned as `Skipped(reason)`; nothing is approximated. Not implemented: K(Z, 1) at p = 2 (Serre's Theorem for Z needs n > 1; K(Z, 1) = S^1 is a low case of its own).
module EMHomologySeries

export Skipped, factor_series, poincare_series, mod_p_betti, admissible_sequences, prime_divisors, canon, kunneth_plain

"A case outside what this file implements, with the reason."
struct Skipped
    reason::String
end

# ---- admissible sequences ----------------------------------------------------------------------------------------------------------------------------------------
# p = 2: the sequences (s_1, ..., s_m), m >= 0, s_m >= 1 with s_i >= 2 s_{i+1} and degree |I| = sum s_i at most D. For p odd: (e_0, s_1, e_1, ..., s_m, e_m) as a pair (es, ss) with length(es) == length(ss) + 1.
# Each is returned as a NamedTuple (es, ss, deg, exc), `es` empty for p = 2.

function sequences_two(D::Int)
    out = NamedTuple{(:es, :ss, :deg, :exc),Tuple{Vector{Int},Vector{Int},Int,Int}}[]
    function grow(ss::Vector{Int}, deg::Int)
        exc = isempty(ss) ? 0 : 2 * ss[1] - deg
        push!(out, (es = Int[], ss = copy(ss), deg = deg, exc = exc))
        hi = isempty(ss) ? D : min(ss[end] ÷ 2, D - deg)               # the next entry s_{m+1} <= s_m / 2 (admissible)
        # build from the left: the next entry is at most half the previous one
        for s in 1:min(hi, D - deg)
            push!(ss, s); grow(ss, deg + s); pop!(ss)
        end
    end
    grow(Int[], 0)
    return out
end

function sequences_odd(p::Int, D::Int)
    out = NamedTuple{(:es, :ss, :deg, :exc),Tuple{Vector{Int},Vector{Int},Int,Int}}[]
    excess(es, ss) = begin
        m = length(ss)
        m == 0 && return es[1]
        e = 2 * ss[m] + es[1] - sum(es[2:end])
        for i in 1:m - 1
            e += 2 * (ss[i] - p * ss[i + 1])
        end
        e
    end
    function grow(es::Vector{Int}, ss::Vector{Int}, deg::Int)
        # `es` has one more entry than `ss`: the sequence (e_0, s_1, e_1, ..., s_m, e_m) is complete
        push!(out, (es = copy(es), ss = copy(ss), deg = deg, exc = excess(es, ss)))
        for s in 1:(2 * (p - 1) > 0 ? D : 0)
            # admissible: s_m >= p s + e_m, so the new entry s <= (s_m - e_m) / p
            (isempty(ss) || s * p + es[end] <= ss[end]) || break
            d = deg + 2 * (p - 1) * s
            d > D && break
            for e in (0, 1)
                d + e > D && continue
                push!(ss, s); push!(es, e)
                grow(es, ss, d + e)
                pop!(ss); pop!(es)
            end
        end
    end
    for e0 in (0, 1)
        e0 > D && continue
        grow([e0], Int[], e0)
    end
    return out
end

"All admissible sequences of degree at most `D` for the prime `p`, as `(es, ss, deg, exc)`."
admissible_sequences(p::Integer, D::Integer) = p == 2 ? sequences_two(Int(D)) : sequences_odd(Int(p), Int(D))

# ---- series -------------------------------------------------------------------------------------------------------------------------------------------------------
# coefficient vectors c[1 + q], q = 0..N

function mul(a::Vector{Int}, b::Vector{Int}, N::Int)
    c = zeros(Int, N + 1)
    for i in 0:N, j in 0:N - i
        (a[i + 1] == 0 || b[j + 1] == 0) && continue
        c[i + j + 1] = Base.checked_add(c[i + j + 1], Base.checked_mul(a[i + 1], b[j + 1]))
    end
    return c
end
one_series(N) = (c = zeros(Int, N + 1); c[1] = 1; c)
function poly_var(d::Int, N::Int)                                  # 1 / (1 - t^d)
    c = zeros(Int, N + 1)
    for q in 0:d:N
        c[q + 1] = 1
    end
    return c
end
function ext_var(d::Int, N::Int)                                   # 1 + t^d
    c = one_series(N)
    d <= N && (c[d + 1] += 1)
    return c
end

"""
    factor_series(p, kind, n, N) -> Vector{Int} or Skipped

The coefficients (degrees 0..N) of the Poincare series of H^*(K(G, n); F_p) for G = Z (`kind = :Z`), Z/p (`:Zp`) or Z/p^k, k >= 2 (`:Zpk`).
"""
function factor_series(p::Integer, kind::Symbol, n::Integer, N::Integer)
    p = Int(p); n = Int(n); N = Int(N)
    kind in (:Z, :Zp, :Zpk) || return Skipped("unknown kind $kind")
    n >= 1 || return Skipped("n = $n < 1")
    if p == 2 && kind === :Z && n == 1
        return Skipped("K(Z, 1) at p = 2: Serre's theorem for Z needs n > 1 (K(Z, 1) = S^1 is checked as a low case)")
    end
    seqs = admissible_sequences(p, max(N - n, 0))
    total = one_series(N)
    for I in seqs
        n + I.deg > N && continue
        keep = if p == 2
            I.exc < n && (kind !== :Z || isempty(I.ss) || I.ss[end] > 1)
        else
            (I.exc < n || (I.exc == n && I.es[1] == 1)) && (kind !== :Z || I.es[end] == 0)
        end
        keep || continue
        d = n + I.deg
        total = mul(total, p == 2 || iseven(d) ? poly_var(d, N) : ext_var(d, N), N)
    end
    return total
end

"The p-adic valuation of `m > 0`."
function valuation(m::Integer, p::Integer)
    v = 0; m = Int(m)
    while m % p == 0
        m ÷= p; v += 1
    end
    return v
end

"""
    poincare_series(p, orders, n, N) -> Vector{Int} or Skipped

The Poincare series (degrees 0..N) of H^*(K(G, n); F_p) for G = the sum of the cyclic groups `orders` (0 for Z, m >= 2 for Z/m), as the product of the series of the factors.
Returns `Skipped(reason)` if a factor is not implemented.
"""
function poincare_series(p::Integer, orders::AbstractVector{<:Integer}, n::Integer, N::Integer)
    total = one_series(Int(N))
    for m in orders
        s = if m == 0
            factor_series(p, :Z, n, N)
        else
            v = valuation(m, p)
            v == 0 ? one_series(Int(N)) : factor_series(p, v == 1 ? :Zp : :Zpk, n, N)
        end
        s isa Skipped && return s
        total = mul(total, s, Int(N))
    end
    return total
end

# ---- the universal coefficient theorem --------------------------------------------------------------------------------------------------------------------------
"""
    mod_p_betti(groups, p) -> Vector{Int}

dim H_q(X; F_p) for q = 0..length(groups) - 1 from the integral groups `groups[q + 1] = (free_rank, torsion)` (invariant factors): rank + the number of cyclic summands of H_q whose order is divisible by `p` +
the same for H_{q-1} (UCT: H_q(X; F_p) = H_q (x) F_p + Tor(H_{q-1}, F_p)). The dimension of H^q(X; F_p) is the same.
"""
function mod_p_betti(groups::AbstractVector, p::Integer)
    t(g) = count(d -> d % p == 0, g[2])
    return [groups[q + 1][1] + t(groups[q + 1]) + (q == 0 ? 0 : t(groups[q])) for q in 0:length(groups) - 1]
end

# ---- prime divisors and the Kunneth formula on plain data (independent of src/AbelianGroups.jl) -------------------------------------------------------------------
"The distinct primes dividing `m`."
function prime_divisors(m::Int)
    ps = Int[]; p = 2
    while p * p <= m
        m % p == 0 && (push!(ps, p); while m % p == 0; m ÷= p; end)
        p += 1
    end
    m > 1 && push!(ps, m)
    return ps
end

# a group as (rank, list of cyclic orders > 1); `canon` gives the canonical form (rank, invariant factors ascending); `kunneth_plain(HA, HB, q)` is H_q(X x Y) from the lists HA, HB of (rank, invariant factors)
function canon(rank::Int, cyc::Vector{Int})
    pp = Dict{Int,Vector{Int}}()
    for d in cyc, p in prime_divisors(d)
        e = 0; m = d
        while m % p == 0; m ÷= p; e += 1; end
        push!(get!(pp, p, Int[]), p^e)
    end
    k = maximum((length(v) for v in values(pp)); init = 0)
    inv = [1 for _ in 1:k]
    for (_, v) in pp
        sort!(v; rev = true)
        for (i, q) in enumerate(v)
            inv[k + 1 - i] *= q                      # the largest prime powers go to the largest invariant factor
        end
    end
    # inv is ascending by construction: smaller prime powers at the front
    return (rank, sort!(inv))
end
function tensor_cyc(a::Tuple{Int,Vector{Int}}, b::Tuple{Int,Vector{Int}})
    rank = a[1] * b[1]
    cyc = Int[]
    for d in b[2], _ in 1:a[1]; push!(cyc, d); end
    for d in a[2], _ in 1:b[1]; push!(cyc, d); end
    for d in a[2], e in b[2]; push!(cyc, gcd(d, e)); end
    return rank, filter(>(1), cyc)
end
tor_cyc(a, b) = filter(>(1), [gcd(d, e) for d in a[2] for e in b[2]])
function kunneth_plain(HA, HB, q::Int)
    rank = 0; cyc = Int[]
    for i in 0:q
        (i + 1 <= length(HA) && q - i + 1 <= length(HB)) || continue
        r, c = tensor_cyc(HA[i + 1], HB[q - i + 1]); rank += r; append!(cyc, c)
    end
    for i in 0:q - 1
        (i + 1 <= length(HA) && q - 1 - i + 1 <= length(HB)) || continue
        append!(cyc, tor_cyc(HA[i + 1], HB[q - 1 - i + 1]))
    end
    return canon(rank, cyc)
end


end # module EMHomologySeries
