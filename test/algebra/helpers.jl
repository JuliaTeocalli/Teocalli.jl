# SPDX-License-Identifier: GPL-3.0-or-later
# Test helpers for the algebra core: random chain complexes with a known homology.
using Random
using Teocalli
using Teocalli: AbelianGroup, direct_sum
eyeint(m) = [i == j ? 1 : 0 for i in 1:m, j in 1:m]

"""
    random_complex_data(rng, xs, ys, diags; nops = 20, maxop = 2)

C_n = X_n ⊕ Y_n of ranks xs[n+1], ys[n+1] (n = 0..top); d_n maps X_n to Y_{n-1} by the diagonal matrix diag(diags[n]) (n = 1..top,
length(diags[n]) <= min(xs[n+1], ys[n])), then the basis of every C_n is changed by a random unimodular S_n (random elementary
operations, multipliers bounded by `maxop`). Returns (dims, mats, expected) with expected[n+1] the AbelianGroup H_n.
"""
function random_complex_data(rng, xs, ys, diags; nops::Int = 20, maxop::Int = 2)
    top = length(xs) - 1
    dims = [xs[n + 1] + ys[n + 1] for n in 0:top]
    D = Matrix{Int}[]
    for n in 1:top
        M = zeros(Int, dims[n], dims[n + 1])
        for (k, d) in enumerate(diags[n])
            M[xs[n] + k, k] = d              # row: Y_{n-1} in C_{n-1} (after the X block), column: X_n
        end
        push!(D, M)
    end
    S = Matrix{Int}[]; Si = Matrix{Int}[]
    for n in 0:top
        m = dims[n + 1]
        s = eyeint(m); si = eyeint(m)
        for _ in 1:(m > 1 ? nops : 0)
            i, j = rand(rng, 1:m), rand(rng, 1:m)
            i == j && continue
            k = rand(rng, -maxop:maxop)
            # row op  s <- E s with E = I + k e_i e_j^T  (row i += k * row j);  si <- si E^{-1} (column j -= k * column i)
            s[i, :] .+= k .* s[j, :]
            si[:, j] .-= k .* si[:, i]
        end
        push!(S, s); push!(Si, si)
    end
    mats = [S[n] * D[n] * Si[n + 1] for n in 1:top]        # S index n is degree n-1
    expected = AbelianGroup[]
    rk(n) = (1 <= n <= top) ? length(diags[n]) : 0
    for n in 0:top
        free = (xs[n + 1] - rk(n)) + (ys[n + 1] - rk(n + 1))
        ds = n + 1 <= top ? [d for d in diags[n + 1] if d > 1] : Int[]
        push!(expected, direct_sum([AbelianGroup(free, Int[]); [AbelianGroup(0, [d]) for d in ds]]))
    end
    return dims, mats, expected
end

# ---- filtered complexes and filtration-lowering perturbations ---------------------------------------------------------

"""
    random_leveled_complex(rng, nlevels, top) -> (dims, mats, levels)

The direct sum of `nlevels` random complexes (degrees 0..top): `levels[n+1][i]` is the level (1..nlevels) of generator i of C_n.
"""
function random_leveled_complex(rng, nlevels::Int, top::Int)
    parts = []
    for l in 1:nlevels
        xs = [rand(rng, 0:2) for _ in 0:top]; ys = [rand(rng, 0:2) for _ in 0:top]
        diags = [Int[rand(rng, [1, 1, 2, 3]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
        push!(parts, random_complex_data(rng, xs, ys, diags; nops = 6))
    end
    dims = [sum(p[1][n + 1] for p in parts) for n in 0:top]
    levels = [vcat([fill(l, parts[l][1][n + 1]) for l in 1:nlevels]...) for n in 0:top]
    mats = Matrix{Int}[]
    for n in 1:top
        M = zeros(Int, dims[n], dims[n + 1]); r = c = 0
        for l in 1:nlevels
            B = parts[l][2][n]
            M[r + 1:r + size(B, 1), c + 1:c + size(B, 2)] .= B
            r += size(B, 1); c += size(B, 2)
        end
        push!(mats, M)
    end
    return dims, mats, levels
end

"""
    random_lowering_perturbation(rng, mats, levels, nlevels; density = 0.3) -> Vector{Matrix{Int}}

For the differentials `mats[n]` (n = 1..top) of a complex whose generators have the given levels and whose differential preserves
the level: the matrices `δ_n` of `D - d`, `D = S d S^-1`, S = 1 + N with N strictly level-lowering in every degree. Then d + δ = D
is a differential and δ strictly lowers the level, so h δ is nilpotent for any level-preserving h.
"""
function random_lowering_perturbation(rng, mats, levels, nlevels::Int; density::Float64 = 0.3)
    top = length(mats)
    S = Matrix{Int}[]; Si = Matrix{Int}[]
    for n in 0:top
        L = levels[n + 1]; m = length(L)
        N = zeros(Int, m, m)
        for i in 1:m, j in 1:m
            L[i] < L[j] && rand(rng) < density && (N[i, j] = rand(rng, [-1, 1]))
        end
        inv = eyeint(m); P = eyeint(m)
        for _ in 1:nlevels
            P = -P * N
            inv += P
        end
        push!(S, eyeint(m) + N); push!(Si, inv)
    end
    return [S[n] * mats[n] * Si[n + 1] - mats[n] for n in 1:top]          # S[n] is degree n-1
end

"The morphism of degree `degree` from `source` to `target` whose matrix on the generators of degree n is `mats[n]` (zero elsewhere)."
function matrix_morphism(source, target, degree::Int, mats::Dict{Int,Matrix{Int}}; name = "m")
    rule = function (n, id)
        M = get(mats, n, nothing)
        M === nothing && return Teocalli.zero_combination(n + degree)
        col = M[:, id]; nz = findall(!iszero, col)
        return Teocalli.Combination(n + degree, Int32.(nz), col[nz])
    end
    return Teocalli.build_morphism(source, target, degree, rule; strategy = :generator, name = name)
end

"The matrix of a morphism on the generators of degree `n` (rows: target of degree n + m.degree, columns: source of degree n)."
function morphism_matrix(m, n::Int)
    M = zeros(Int, Teocalli.generator_count(m.target, n + m.degree), Teocalli.generator_count(m.source, n))
    for j in 1:size(M, 2), (i, v) in Teocalli.terms(Teocalli.apply_to_generator(m, n, j))
        M[i, j] = v
    end
    return M
end

"A random unimodular matrix and its inverse, from `nops` elementary row operations."
function random_unimodular(rng, m::Int, nops::Int; maxop::Int = 1)
    s = eyeint(m); si = eyeint(m)
    for _ in 1:(m > 1 ? nops : 0)
        i, j = rand(rng, 1:m), rand(rng, 1:m)
        i == j && continue
        k = rand(rng, -maxop:maxop)
        s[i, :] .+= k .* s[j, :]
        si[:, j] .-= k .* si[:, i]
    end
    return s, si
end

"""
    random_reduction_onto(rng, C, top; maxpairs = 2, nops = 8) -> Reduction

A reduction `T => C` of a bigger complex onto the effective complex `C` (generators in degrees 0..top): `T` has, besides the generators
of `C`, up to `maxpairs` contractible pairs `d b = a + z` in each degree (`z` a boundary of `C`), then its basis is changed by a random
unimodular matrix in every degree. f, g, h are explicit matrices (`f` kills `b`, sends `a` to `-z`; `h a = b`).
"""
function random_reduction_onto(rng, C, top::Int; maxpairs::Int = 2, nops::Int = 8)
    cn = [Teocalli.generator_count(C, n) for n in 0:top]
    p = [n < top ? rand(rng, 0:maxpairs) : 0 for n in 0:top]                      # pairs (a in degree n, b in degree n + 1)
    tn(n) = cn[n + 1] + p[n + 1] + (n >= 1 ? p[n] : 0)
    dC(n) = Matrix(Teocalli.dmatrix(C, n))
    Z = [[dC(m + 1) * rand(rng, -1:1, cn[m + 2]) for _ in 1:p[m + 1]] for m in 0:top - 1]       # z_j in C_m, m = 0..top-1
    dT = Matrix{Int}[]
    for m in 0:top - 1
        n = m + 1
        M = zeros(Int, tn(m), tn(n))
        M[1:cn[m + 1], 1:cn[n + 1]] .= dC(n)
        for j in 1:p[m + 1]
            col = cn[n + 1] + p[n + 1] + j
            M[1:cn[m + 1], col] .= Z[m + 1][j]
            M[cn[m + 1] + j, col] = 1
        end
        push!(dT, M)
    end
    F = Matrix{Int}[]; G = Matrix{Int}[]; H = Matrix{Int}[]
    for n in 0:top
        f = zeros(Int, cn[n + 1], tn(n)); f[1:cn[n + 1], 1:cn[n + 1]] .= eyeint(cn[n + 1])
        for j in 1:p[n + 1]
            f[:, cn[n + 1] + j] .= -Z[n + 1][j]
        end
        g = zeros(Int, tn(n), cn[n + 1]); g[1:cn[n + 1], :] .= eyeint(cn[n + 1])
        push!(F, f); push!(G, g)
        if n < top
            h = zeros(Int, tn(n + 1), tn(n))
            for j in 1:p[n + 1]
                h[cn[n + 2] + p[n + 2] + j, cn[n + 1] + j] = 1
            end
            push!(H, h)
        end
    end
    S = Matrix{Int}[]; Si = Matrix{Int}[]
    for n in 0:top
        s, si = random_unimodular(rng, tn(n), nops)
        push!(S, s); push!(Si, si)
    end
    dT2 = [S[n] * dT[n] * Si[n + 1] for n in 1:top]                              # S[n] has index degree n - 1
    T = Teocalli.complex_from_matrices([tn(n) for n in 0:top], dT2; name = "T")
    f = matrix_morphism(T, C, 0, Dict(n => F[n + 1] * Si[n + 1] for n in 0:top); name = "f")
    g = matrix_morphism(C, T, 0, Dict(n => S[n + 1] * G[n + 1] for n in 0:top); name = "g")
    h = matrix_morphism(T, T, 1, Dict(n => S[n + 2] * H[n + 1] * Si[n + 1] for n in 0:top - 1); name = "h")
    return Teocalli.build_reduction(T, C, f, g, h; name = "random")
end
