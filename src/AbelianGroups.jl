# SPDX-License-Identifier: GPL-3.0-or-later
# Abelian groups as typed values: free rank plus invariant factors. Never parse printed homology.
# The Smith form follows Cohen, "A Course in Computational Algebraic Number Theory", 2.4.

import Nemo

"""
    AbelianGroup(free_rank, torsion)

The group ``\\mathbb{Z}^{r} \\oplus \\mathbb{Z}/d_1 \\oplus \\cdots \\oplus \\mathbb{Z}/d_k`` with `r = free_rank` and invariant factors ``1 < d_1 \\mid d_2 \\mid \\cdots \\mid d_k`` (so `torsion` is sorted
ascending). Same shape as the `{"free_rank", "torsion"}` JSON objects of the reference data.

**Method.** Smith normal form.

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
struct AbelianGroup
    free_rank::Int
    torsion::Vector{Int}
    function AbelianGroup(free_rank::Integer, torsion::AbstractVector{<:Integer})
        free_rank >= 0 || throw(ArgumentError("negative free rank"))
        all(>(1), torsion) || throw(ArgumentError("invariant factors must be > 1"))
        all(i -> torsion[i + 1] % torsion[i] == 0, 1:length(torsion) - 1) ||
            throw(ArgumentError("invariant factors must divide each other, ascending"))
        new(Int(free_rank), Int.(torsion))
    end
end

Base.:(==)(a::AbelianGroup, b::AbelianGroup) = a.free_rank == b.free_rank && a.torsion == b.torsion
Base.hash(a::AbelianGroup, h::UInt) = hash(a.torsion, hash(a.free_rank, hash(:AbelianGroup, h)))
Base.iszero(a::AbelianGroup) = a.free_rank == 0 && isempty(a.torsion)

function Base.show(io::IO, a::AbelianGroup)
    parts = String[]
    a.free_rank > 0 && push!(parts, a.free_rank == 1 ? "Z" : "Z^$(a.free_rank)")
    append!(parts, "Z/$d" for d in a.torsion)
    print(io, isempty(parts) ? "0" : join(parts, " + "))
end

"The summands of the group as strings: `Z`, `Z^3`, then `Z/2`, `Z/4` (one entry per invariant factor)."
function group_parts(a::AbelianGroup)
    parts = String[]
    a.free_rank > 0 && push!(parts, a.free_rank == 1 ? "Z" : "Z^$(a.free_rank)")
    append!(parts, "Z/$d" for d in a.torsion)
    return parts
end

# the readable form, as in a REPL: Z ⊕ Z/2 (the compact `show` and `string` keep the ASCII `Z + Z/2` that the reports use)
function Base.show(io::IO, ::MIME"text/plain", a::AbelianGroup)
    parts = group_parts(a)
    print(io, isempty(parts) ? "0" : join(parts, " ⊕ "))
end

"""
    abelian_group_from_relations(M, ncols) -> AbelianGroup

The cokernel ``\\mathbb{Z}^{ncols}`` / (row space of `M`), `M` an r × ncols integer matrix. Overflow of the invariant factors in `Int` is an
`OverflowError`, never a wraparound.

**Method.** Smith normal form (Nemo `snf`).

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
function abelian_group_from_relations(M::AbstractMatrix{<:Integer}, ncols::Integer)
    size(M, 2) == ncols || throw(DimensionMismatch("matrix has $(size(M, 2)) columns, expected $ncols"))
    (size(M, 1) == 0 || ncols == 0) && return AbelianGroup(ncols, Int[])
    S = Nemo.snf(eltype(M) === Int ? Nemo.matrix(Nemo.ZZ, Matrix{Int}(M)) : Nemo.matrix(Nemo.ZZ, Matrix{BigInt}(M)))
    diag = Int[]
    for k in 1:min(size(M)...)
        d = S[k, k]
        iszero(d) && continue
        try
            push!(diag, abs(Int(d)))
        catch e
            e isa InexactError ? throw(OverflowError("Smith form entry $d does not fit in Int")) : rethrow()
        end
    end
    return AbelianGroup(ncols - length(diag), sort!(filter(>(1), diag)))
end

"JSON-ready form, the shape of the reference data."
group_dict(a::AbelianGroup) = Dict{String,Any}("free_rank" => a.free_rank, "torsion" => a.torsion)

"""
    direct_sum(groups) -> AbelianGroup

The direct sum, with invariant factors recomputed (``\\mathbb{Z}/2`` ⊕ ``\\mathbb{Z}/3 = \\mathbb{Z}/6``).

**Method.** Smith form of the diagonal relation matrix.

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
function direct_sum(groups)
    free = sum((g.free_rank for g in groups); init = 0)
    tors = reduce(vcat, (g.torsion for g in groups); init = Int[])
    n = length(tors) + free
    M = zeros(Int, length(tors), n)
    for (i, d) in enumerate(tors)
        M[i, i] = d
    end
    return abelian_group_from_relations(M, n)
end

"""
    group_from_cyclic(free_rank, orders) -> AbelianGroup

`Z^free_rank` plus a cyclic group ``\\mathbb{Z}/d`` for every `d` in `orders` (entries 1 are dropped), with invariant factors recomputed.

**Method.** Smith form of the diagonal relation matrix, as `direct_sum`.

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
group_from_cyclic(free_rank::Integer, orders) =
    direct_sum([AbelianGroup(free_rank, Int[]); [AbelianGroup(0, [d]) for d in orders if d > 1]])

"""
    tensor_group(a, b) -> AbelianGroup

`a (x) b` for finitely generated abelian groups: Z (x) G = G and ``\\mathbb{Z}/m`` (x) ``\\mathbb{Z}/n = \\mathbb{Z}``/gcd(m, n).

**Method.** Bilinearity of ``\\otimes`` on the cyclic summands.

**Reference.** Hatcher, Algebraic Topology, Appendix 3.A.
"""
function tensor_group(a::AbelianGroup, b::AbelianGroup)
    ds = Int[]
    append!(ds, Iterators.flatten(fill(d, a.free_rank) for d in b.torsion))
    append!(ds, Iterators.flatten(fill(d, b.free_rank) for d in a.torsion))
    for x in a.torsion, y in b.torsion
        push!(ds, gcd(x, y))
    end
    return group_from_cyclic(a.free_rank * b.free_rank, ds)
end

"""
    tor_group(a, b) -> AbelianGroup

`Tor(a, b)`: Tor(Z, G) = 0 and Tor(``\\mathbb{Z}/m``, ``\\mathbb{Z}/n``) = Z/gcd(m, n).

**Method.** Bilinearity of Tor on the cyclic summands.

**Reference.** Hatcher, Algebraic Topology, Appendix 3.A.
"""
tor_group(a::AbelianGroup, b::AbelianGroup) = group_from_cyclic(0, [gcd(x, y) for x in a.torsion for y in b.torsion])

"""
    kunneth(HX, HY, n) -> AbelianGroup

``H_{n}`` of the tensor product of two complexes of free abelian groups from their homology (`HX[p + 1]` is ``H_{p}``, degrees outside the
vector are 0): `sum_{p+q=n} H_p (x) H_q  +  sum_{p+q=n-1} Tor(H_p, H_q)`.

**Method.** Algebraic Kunneth formula (the sequence splits, not naturally).

**Reference.** Hatcher, Algebraic Topology, Thm 3B.6.
"""
function kunneth(HX::AbstractVector{AbelianGroup}, HY::AbstractVector{AbelianGroup}, n::Integer)
    Hx(p) = 1 <= p + 1 <= length(HX) ? HX[p + 1] : AbelianGroup(0, Int[])
    Hy(q) = 1 <= q + 1 <= length(HY) ? HY[q + 1] : AbelianGroup(0, Int[])
    parts = AbelianGroup[]
    for p in 0:n
        push!(parts, tensor_group(Hx(p), Hy(n - p)))
    end
    for p in 0:(n - 1)
        push!(parts, tor_group(Hx(p), Hy(n - 1 - p)))
    end
    return direct_sum(parts)
end

"The prime factorisation of `m >= 1` as `Dict(prime => exponent)` (trial division: the invariant factors that occur are small)."
function prime_factors(m::Integer)
    f = Dict{Int,Int}(); n = Int(m); p = 2
    while p * p <= n
        while n % p == 0
            f[p] = get(f, p, 0) + 1; n ÷= p
        end
        p += 1
    end
    n > 1 && (f[n] = get(f, n, 0) + 1)
    return f
end

"The exponents (descending, `typemax(Int)` for a Z summand) of the p-primary part of the group, one per cyclic summand."
function p_exponents(a::AbelianGroup, p::Integer)
    ex = Int[get(prime_factors(d), Int(p), 0) for d in a.torsion]
    filter!(>(0), ex)
    append!(ex, fill(typemax(Int), a.free_rank))
    return sort!(ex; rev = true)
end

"""
    is_quotient(a, b) -> Bool

`true` iff the finitely generated abelian group `b` is a quotient of `a`. For each prime `p`, the p-primary exponents of `b` (descending, `Z` counting as
infinite) must be dominated termwise by those of `a` (`b` has no more cyclic summands than `a`), the dominance criterion for quotients of
modules over a discrete valuation ring; a free summand of `b` needs a free summand of `a` to map onto.

**Method.** Smith form (invariant factors) and the structure theorem over ``\\mathbb{Z}_{(p)}`` for each prime.

**Reference.** Cohen, A Course in Computational Algebraic Number Theory, 2.4.
"""
function is_quotient(a::AbelianGroup, b::AbelianGroup)
    primes = Set{Int}(); for d in vcat(a.torsion, b.torsion), p in keys(prime_factors(d)); push!(primes, p); end
    # a free summand of b is a prime-independent condition (any prime would do): it needs rank(a) >= rank(b) free summands
    b.free_rank <= a.free_rank || return false
    isempty(primes) && return b.free_rank <= a.free_rank
    for p in primes
        ea = p_exponents(a, p); eb = p_exponents(b, p)
        length(eb) <= length(ea) || return false
        all(i -> eb[i] <= ea[i], eachindex(eb)) || return false
    end
    return true
end
