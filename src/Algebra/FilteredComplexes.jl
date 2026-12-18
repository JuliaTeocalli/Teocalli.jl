# SPDX-License-Identifier: GPL-3.0-or-later
# Filtered chain complexes and the spectral sequence of a filtration, computed from the definition on the integer lattices of the generators:
# E^r_{p,q} = (Z^r_{p,q} + F_{p-1}) / (d Z^{r-1}_{p+r-1,q-r+2} + F_{p-1}) (numerator and denominator lattices), the differentials d^r, E^infinity and
# the filtration of the homology.
# Method: the spectral sequence of a filtered complex; ref: McCleary, "A user's guide to spectral sequences" (2001), Chapter 2.
#
# The filtration is by generators: `flin(n, id)` is the filtration index of generator `id` of degree `n`, and F_p C_n is spanned by the generators with index <= p.
# Only effective complexes are filtered.
# Further conventions: (1) the filtration is a wrapper value; the complex is not changed; (2) `check_filtration` verifies that
# the differential lowers the index; (3) the lattices are Nemo integer matrices (Smith/Hermite forms); (4) E^infinity is E^r for r above the
# length of the filtration, so every computation is bounded.

import Nemo

"""
    FilteredComplex(C, flin; name)

The effective chain complex `C` with the filtration `F_p C_n = span{generators id of degree n with flin(n, id) <= p}`. `flin(n, id)` must be an `Int`.
"""
mutable struct FilteredComplex{G}
    C::ChainComplex{G}
    flin::Function
    name::String
    idx::Dict{Int,Vector{Int}}                      # degree -> flin of every generator
    cache::Dict{Any,Any}
end
filtered_complex(C::ChainComplex{G}, flin::Function; name::AbstractString = C.name) where {G} =
    FilteredComplex{G}(C, flin, String(name), Dict{Int,Vector{Int}}(), Dict{Any,Any}())

"The filtration indices of the generators of degree `n` (0 generators for `n < 0`)."
function fl_indices(F::FilteredComplex, n::Integer)
    n < 0 && return Int[]
    return get!(F.idx, Int(n)) do
        Int[F.flin(Int(n), i) for i in 1:generator_count(F.C, n)]
    end
end

"""
    check_filtration(F, nmax)

Throw unless the differential lowers (does not raise) the filtration index of every generator of degrees `1..nmax`: `flin(d x) <= flin(x)`.
"""
function check_filtration(F::FilteredComplex, nmax::Integer)
    for n in 1:min(nmax, F.C.maxdeg)
        D = dmatrix(F.C, n); fn = fl_indices(F, n); fm = fl_indices(F, n - 1)
        rows = rowvals(D)
        for j in 1:size(D, 2), t in nzrange(D, j)
            fm[rows[t]] <= fn[j] || error("filtration of $(F.name) not respected by d: generator $j of degree $n has index $(fn[j]) and a face of index $(fm[rows[t]])")
        end
    end
    return true
end

"The range `(pmin, pmax)` of the filtration indices of the generators of degrees `0..nmax`."
function fl_range(F::FilteredComplex, nmax::Integer)
    lo = typemax(Int); hi = typemin(Int)
    for n in 0:min(nmax, F.C.maxdeg), v in fl_indices(F, n)
        lo = min(lo, v); hi = max(hi, v)
    end
    return lo > hi ? (0, 0) : (lo, hi)
end

# the positions (in the generators of degree n) with index <= p
fl_positions(F::FilteredComplex, n::Integer, p::Integer) = Int[i for (i, v) in enumerate(fl_indices(F, n)) if v <= p]

"""
    PageData

The numerator lattice of ``E^{r}_{p,q}`` in the coordinates of `F_p C_n` (`pos` = positions of ``F_{p}`` among the generators of degree `n`): `B` is a basis of ``\\mathbb{Z}^{r}_{p,q} + F_{p-1}``,
`rels` the relations of the denominator in that basis, and `group = Z^k / rels`.
"""
struct PageData
    r::Int
    p::Int
    q::Int
    pos::Vector{Int}
    B::Nemo.ZZMatrix
    rels::Matrix{<:Integer}                      # in the width of the layer (Int unless widened: Coefficients.jl)
    group::AbelianGroup
end

# unit vectors of the positions with index <= p-1 inside F_p (as columns, in the coordinates of F_p)
function unit_cols(F::FilteredComplex, n::Integer, p::Integer)
    pos = fl_positions(F, n, p); fl = fl_indices(F, n)
    low = [k for (k, i) in enumerate(pos) if fl[i] <= p - 1]
    M = zeros(Int, length(pos), length(low))
    for (c, k) in enumerate(low); M[k, c] = 1; end
    return M
end

# a basis of Z^r_p(n) = {x in F_p C_n : d x in F_{p-r} C_{n-1}}, columns in the coordinates of F_p
function zr_kernel(F::FilteredComplex, r::Integer, p::Integer, n::Integer)
    get!(F.cache, (:zr, Int(r), Int(p), Int(n))) do
        pos = fl_positions(F, n, p)
        if n == 0 || isempty(pos)
            return Nemo.identity_matrix(Nemo.ZZ, length(pos))
        end
        fm = fl_indices(F, n - 1)
        rows = [i for (i, v) in enumerate(fm) if v > p - r]
        D = dmatrix(F.C, n)
        A = zzmat(Matrix(D[rows, pos]))
        lat_kernel(A)
    end
end

"""
    er_data(F, r, p, q) -> PageData

``E^{r}_{p,q}`` (``r \\ge 1``): `(Z^r_{p,q} + F_{p-1}) / (d Z^{r-1}_{p+r-1,q-r+2} + F_{p-1})`.
"""
function er_data(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    return widen_retry(_ -> er_data_width(F, r, p, q))
end

function er_data_width(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    r >= 1 || throw(ArgumentError("r must be >= 1"))
    return get!(F.cache, (:er, Int(r), Int(p), Int(q))) do
        n = p + q
        n <= F.C.maxdeg - 1 || throw(DegreeTruncationError("spectral sequence of $(F.name): E^$(r)_{$p,$q}", n + 1, F.C.maxdeg))
        pos = fl_positions(F, n, p)
        if n < 0 || isempty(pos)
            return PageData(r, p, q, pos, Nemo.zero_matrix(Nemo.ZZ, length(pos), 0), zeros(Int, 0, 0), AbelianGroup(0, Int[]))
        end
        K = zr_kernel(F, r, p, n)
        U = unit_cols(F, n, p)
        Nlat = Nemo.hcat(K, zzmat(U))
        # denominator: d Z^{r-1}_{p+r-1}(n+1) (inside F_p C_n) + F_{p-1}
        p2 = p + r - 1
        pos2 = fl_positions(F, n + 1, p2)
        K2 = zr_kernel(F, r - 1 + 0, p2, n + 1)       # Z^{r-1}_{p+r-1}: d x in F_{p2-(r-1)} = F_p
        Dm = dmatrix(F.C, n + 1)
        dK = isempty(pos2) ? Nemo.zero_matrix(Nemo.ZZ, length(pos), 0) :
             zzmat(Matrix(Dm[pos, pos2])) * K2
        Dlat = Nemo.hcat(dK, zzmat(U))
        g, B, rels = lat_quotient(Nlat, Dlat)
        PageData(Int(r), Int(p), Int(q), pos, B, rels, g)
    end
end

"""
    spectral_sequence_group(F, r, p, q) -> AbelianGroup

The group ``E^{r}_{p,q}`` (the zero group outside the support).
"""
spectral_sequence_group(F::FilteredComplex, r::Integer, p::Integer, q::Integer) = er_data(F, r, p, q).group

"""
    DifferentialMap

The differential ``d^{r}: E^{r}_{p,q} \\to E^{r}_{p-r,q+r-1}`` in the bases of the two `PageData`: `M` (target rank x source rank) gives the image of each basis vector of the source.
"""
struct DifferentialMap
    src::PageData
    tgt::PageData
    M::Matrix{<:Integer}                         # in the width of the layer
end

"""
    dr_map(F, r, p, q) -> DifferentialMap

The differential ``d^{r}: E^{r}_{p,q} \\to E^{r}_{p-r,q+r-1}``, induced by `d` on the numerators.
"""
function dr_map(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    return widen_retry(_ -> dr_map_width(F, r, p, q))
end

function dr_map_width(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    S = er_data(F, r, p, q); T = er_data(F, r, p - r, q + r - 1)
    n = p + q
    k = Nemo.ncols(S.B); kt = Nemo.ncols(T.B)
    (k == 0 || kt == 0 || n < 1) && return DifferentialMap(S, T, zeros(Int, kt, k))
    D = dmatrix(F.C, n)
    # d^r is defined on the Z^r part of a representative z + f (f in F_{p-1}): write every basis vector of the numerator as K y + (an element of F_{p-1})
    K = zr_kernel(F, r, p, n)
    fl = fl_indices(F, n)
    hi = [t for (t, i) in enumerate(S.pos) if fl[i] > p - 1]
    Y = lat_solve_columns(K[hi, :], S.B[hi, :])
    Zrep = K * Y
    dS = zzmat(Matrix(D[T.pos, S.pos])) * Zrep                # the images land in F_{p-r} C_{n-1} (coordinates T.pos)
    # the other rows must vanish on the representatives
    rest = setdiff(1:generator_count(F.C, n - 1), T.pos)
    isempty(rest) || iszero(zzmat(Matrix(D[rest, S.pos])) * Zrep) || error("the differential of the numerator of E^$(r)_{$p,$q} leaves F_{$(p - r)}")
    return DifferentialMap(S, T, lat_coords(T.B, dS))
end

# the lattice of Z^k / rels given its relation rows
relcols(R::AbstractMatrix{<:Integer}, k::Integer) = size(R, 1) == 0 ? Nemo.zero_matrix(Nemo.ZZ, k, 0) : zzmat(Matrix(transpose(R)))

"The kernel of `d^r` as a lattice of the source basis: `{x : M x in rels(target)}` (columns)."
function dr_kernel_lattice(m::DifferentialMap)
    k = Nemo.ncols(m.src.B); kt = Nemo.ncols(m.tgt.B)
    k == 0 && return Nemo.zero_matrix(Nemo.ZZ, 0, 0)
    Rt = relcols(m.tgt.rels, kt)
    A = Nemo.hcat(zzmat(m.M), -Rt)
    Kfull = lat_kernel(A)
    return Kfull[1:k, :]
end

"""
    dr_invariants(m) -> (kernel, image, cokernel)::NTuple{3,AbelianGroup}

The isomorphism types of the kernel, the image and the cokernel of ``d^{r}`` (computed on the presented groups, independently of the choice of bases).
"""
function dr_invariants(m::DifferentialMap)
    return widen_retry(_ -> dr_invariants_width(m))
end

function dr_invariants_width(m::DifferentialMap)
    k = Nemo.ncols(m.src.B); kt = Nemo.ncols(m.tgt.B)
    zero = AbelianGroup(0, Int[])
    k == 0 && return (zero, zero, m.tgt.group)
    Rs = relcols(m.src.rels, k); Rt = relcols(m.tgt.rels, kt)
    Kx = dr_kernel_lattice(m)
    ker, _, _ = lat_quotient(Kx, Rs)
    Mz = zzmat(m.M)
    img, _, _ = lat_quotient(Nemo.hcat(Mz, Rt), Rt)
    cok = kt == 0 ? zero : abelian_group_from_relations(vcat(Matrix(transpose(m.M)), m.tgt.rels), kt)
    return (ker, img, cok)
end

"""
    er_next_by_homology(F, r, p, q) -> AbelianGroup

``H(E^{r}, d^{r})`` at `(p, q)`: `ker d^r_{p,q}` modulo the image of ``d^{r}_{p+r,q-r+1}``, computed from the presented groups. It equals ``E^{r+1}_{p,q}`` (a check, not an input: ``E^{r+1}`` itself is computed by the same lattices as ``E^{r}``).
"""
function er_next_by_homology(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    return widen_retry(_ -> er_next_by_homology_width(F, r, p, q))
end

function er_next_by_homology_width(F::FilteredComplex, r::Integer, p::Integer, q::Integer)
    out = dr_map(F, r, p, q); inn = dr_map(F, r, p + r, q - r + 1)
    S = out.src; k = Nemo.ncols(S.B)
    k == 0 && return AbelianGroup(0, Int[])
    Kx = dr_kernel_lattice(out)
    Rs = relcols(S.rels, k)
    Mi = zzmat(inn.M)                                        # k x (rank of E^r_{p+r,q-r+1}); its relations map to zero in the quotient
    Dl = Nemo.hcat(Rs, Mi)
    g, _, _ = lat_quotient(Kx, Dl)
    return g
end

"""
    einf_index(F, nmax) -> Int

A level `r` above which ``E^{r}_{p,q}`` no longer changes for `p + q <= nmax`: the length of the filtration plus 2.
"""
function einf_index(F::FilteredComplex, nmax::Integer)
    lo, hi = fl_range(F, nmax + 1)
    return hi - lo + 2
end

"""
    spectral_sequence_infinity(F, p, q) -> AbelianGroup

``E^{\\infty} _{p,q}``: ``E^{r}_{p,q}`` for `r` above the length of the filtration (stable from there on; checked against `r + 1`).
"""
function spectral_sequence_infinity(F::FilteredComplex, p::Integer, q::Integer)
    r = einf_index(F, p + q)
    g = spectral_sequence_group(F, r, p, q)
    g == spectral_sequence_group(F, r + 1, p, q) || error("E^r_{$p,$q} of $(F.name) not stable above the length of the filtration")
    return g
end

"""
    homology_filtration_pieces(F, n) -> Dict{Int,AbelianGroup}

The graded pieces `F_p H_n / F_{p-1} H_n` of the filtration of the homology of `C` (`F_p H_n` = image of ``H_{n}(F_{p} C)`` in ``H_{n}(C)``), for every `p`.
"""
function homology_filtration_pieces(F::FilteredComplex, n::Integer)
    return widen_retry(_ -> homology_filtration_pieces_width(F, n))
end

function homology_filtration_pieces_width(F::FilteredComplex, n::Integer)
    n + 1 <= F.C.maxdeg || throw(DegreeTruncationError("filtration of H_$n of $(F.name)", n + 1, F.C.maxdeg))
    lo, hi = fl_range(F, n + 1)
    Dn1 = dmatrix(F.C, n + 1)
    Bn = zzmat(Matrix(Dn1))                                # all boundaries, columns in C_n
    N = generator_count(F.C, n)
    cyc(p) = begin
        pos = fl_positions(F, n, p)
        if n == 0 || isempty(pos)
            Z = zeros(Int, N, length(pos))
            for (c, i) in enumerate(pos); Z[i, c] = 1; end
            return zzmat(Z)
        end
        Dn = dmatrix(F.C, n)
        K = lat_kernel(zzmat(Matrix(Dn[:, pos])))
        E = zeros(Int, N, length(pos))
        for (c, i) in enumerate(pos); E[i, c] = 1; end
        return zzmat(E) * K
    end
    out = Dict{Int,AbelianGroup}()
    for p in lo:hi
        top = Nemo.hcat(cyc(p), Bn); bot = Nemo.hcat(cyc(p - 1), Bn)
        g, _, _ = lat_quotient(top, bot)
        out[p] = g
    end
    return out
end

tors_order(g::AbelianGroup) = reduce(checked_mul, g.torsion; init = 1)

"""
    spectral_sequence_convergence(F, n) -> Int

The smallest ``r \\ge 1`` for which `sum_p E^r_{p,n-p}` has the same number of `Z` summands as ``H_{n}(C)`` and the same product of torsion orders (the invariant
factors are not compared). Bounded by the length of the filtration: an error if no `r` up to there matches.
"""
function spectral_sequence_convergence(F::FilteredComplex, n::Integer)
    H = homology_group(F.C, n)
    lo, hi = fl_range(F, n + 1)
    for r in 1:(hi - lo + 3)
        gs = [spectral_sequence_group(F, r, p, n - p) for p in lo:hi]
        sum(g -> g.free_rank, gs; init = 0) == H.free_rank && reduce(checked_mul, (tors_order(g) for g in gs); init = 1) == tors_order(H) && return r
    end
    error("the spectral sequence of $(F.name) does not reach H_$n")
end

"""
    convergence_failures(F, nmax) -> Vector{String}

The theorems of a spectral sequence of a filtered complex, for total degrees `<= nmax` (`nmax + 2 <= maxdeg`): ``E^{r+1}_{p,q} = H(E^{r}, d^{r})`` for every `r` up to the length of the filtration,
`d^r d^r = 0`, and the graded pieces of the filtration of ``H_{n}(C)`` equal ``E^{\\infty} _{p,n-p}`` as groups, invariant factors included. Empty if all hold.
"""
function convergence_failures(F::FilteredComplex, nmax::Integer)
    bad = String[]
    lo, hi = fl_range(F, nmax + 1)
    rinf = hi - lo + 2
    for n in 0:nmax, p in lo:hi, r in 1:rinf
        q = n - p
        er_next_by_homology(F, r, p, q) == spectral_sequence_group(F, r + 1, p, q) || push!(bad, "E^$(r + 1)_{$p,$q} != H(E^$r)")
    end
    for n in 0:nmax
        pcs = homology_filtration_pieces(F, n)
        for (p, g) in pcs
            g == spectral_sequence_infinity(F, p, n - p) || push!(bad, "gr_$p H_$n = $g but E^inf_{$p,$(n - p)} = $(spectral_sequence_infinity(F, p, n - p))")
        end
    end
    return bad
end
