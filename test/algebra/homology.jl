# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: unit-pivot elimination and homology with cycle and cocycle representatives.
using Test
using Random
using Teocalli
using Teocalli: AbelianGroup, Combination, zero_combination, term_combination, add_combinations, n_combination, lincomb, terms, complex_from_matrices,
    simplicial_chain_complex, homology_group, homology, cocycle, cocycle_morphism, generator_count, differential_of_combination, differential_of_generator, dmatrix,
    truncate_degree, DegreeTruncationError, apply, z_chain_complex, SparseMatrix, axpy_col!, delete_row!, delete_col!, getentry, eliminate!,
    heap_push!, heap_pop!
using SparseArrays
include("helpers.jl")

subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in subsets(v - 1, k - 1)]
simplex_boundary(d) = [collect(s) for s in subsets(d + 2, d + 1)]
torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]
G(r, t...) = AbelianGroup(r, collect(Int, t))

# every claim about the transforms of H_n(C), checked on the complex itself
function check_transforms(C, n, H, rng)
    @test H.degree == n
    @test H.group == homology_group(C, n)
    @test length(H.cycles) == length(H.cocycles) == length(H.moduli) == H.group.free_rank + length(H.group.torsion)
    @test H.moduli == [H.group.torsion; zeros(Int, H.group.free_rank)]
    N = generator_count(C, n)
    for (j, z) in enumerate(H.cycles)
        @test z.degree == n
        @test iszero(differential_of_combination(C, z))                                          # a cycle
    end
    # f g = 1 on the classes: coordinates of the representatives
    for (j, z) in enumerate(H.cycles)
        e = zeros(Int, length(H.cycles)); e[j] = 1
        @test cocycle(H, z) == [d == 0 ? e[i] : mod(e[i], d) for (i, d) in enumerate(H.moduli)]
    end
    # cocycles vanish on boundaries (mod the order of the summand)
    for b in 1:generator_count(C, n + 1)
        bd = differential_of_generator(C, n + 1, b)
        for (i, phi) in enumerate(H.cocycles)
            @test phi(bd) == 0
        end
    end
    # coordinates of a random cycle: sum k_j z_j + boundary of a random chain
    if !isempty(H.cycles)
        ks = [rand(rng, -3:3) for _ in H.cycles]
        x = lincomb(n, H.cycles, ks)
        M = generator_count(C, n + 1)
        if M > 0
            wids = Int32[i for i in 1:M if rand(rng) < 0.5]
            w = Combination(n + 1, wids, [rand(rng, [-2, -1, 1, 2]) for _ in wids])
            x = add_combinations(x, differential_of_combination(C, w))
        end
        @test iszero(differential_of_combination(C, x))
        @test cocycle(H, x) == [d == 0 ? k : mod(k, d) for (k, d) in zip(ks, H.moduli)]
    end
    # the morphism form: values at most one term of the unit complex, and the right coordinate on a representative
    Z = z_chain_complex()
    for i in eachindex(H.cocycles)
        m = cocycle_morphism(H, i, C; z = Z)
        @test m.degree == -n && m.target === Z
        for g in 1:min(N, 5)
            @test length(apply(m, term_combination(n, g))) <= 1
        end
        v = apply(m, H.cycles[i])
        d = H.moduli[i]
        raw = iszero(v) ? 0 : v.coefficients[1]                      # the integer pairing, not reduced modulo the order
        @test (d == 0 ? raw : mod(raw, d)) == cocycle(H, H.cycles[i])[i]
    end
end

@testset "elimination internals" begin
    rng = Xoshiro(3)
    @testset "heap" begin
        for _ in 1:20
            h = NTuple{4,Int}[]
            xs = [(rand(rng, 0:9), rand(rng, 0:9), rand(rng, 0:9), rand(rng, 1:2)) for _ in 1:rand(rng, 1:60)]
            foreach(x -> heap_push!(h, x), xs)
            @test [heap_pop!(h) for _ in xs] == sort(xs)
        end
    end
    @testset "sparse matrix operations keep the row index consistent" begin
        for _ in 1:30
            S = sparse(rand(rng, -2:2, 6, 5))
            M = SparseMatrix(S)
            D = Matrix(S)
            for _ in 1:10
                j, k = rand(rng, 1:5), rand(rng, 1:5); s = rand(rng, -2:2)
                j == k && continue
                axpy_col!(M, j, s, k); D[:, j] .+= s .* D[:, k]
            end
            delete_row!(M, 2); D[2, :] .= 0
            delete_col!(M, 4); D[:, 4] .= 0
            @test [getentry(M, i, j) for i in 1:6, j in 1:5] == D
            @test all(Set(Int32(j) for j in 1:5 if D[i, j] != 0) == M.rc[i] for i in 1:6)
        end
    end
    @testset "unit pivots are exhausted, and only they" begin
        C = simplicial_chain_complex(torus7)
        A = SparseMatrix(dmatrix(C, 1)); B = SparseMatrix(dmatrix(C, 2))
        alive, steps = eliminate!(A, B)
        @test !any(abs(v) == 1 for M in (A, B) for c in M.cv for v in c)
        @test count(alive) >= 2                       # H_1(torus) = Z^2 survives
        @test count(alive) + length(steps) == generator_count(C, 1)                  # every step removes one generator of C_1
        @test all(s -> !alive[s.a], steps)
    end
end

@testset "homology of known complexes" begin
    cases = [
        ("point", [[0]], [G(1)]),
        ("S^0", [[0], [1]], [G(2)]),
        ("segment", [[0, 1]], [G(1)]),
        ("circle", simplex_boundary(1), [G(1), G(1)]),
        ("S^2", simplex_boundary(2), [G(1), G(0), G(1)]),
        ("S^3", simplex_boundary(3), [G(1), G(0), G(0), G(1)]),
        ("simplex", [[1, 2, 3, 4]], [G(1), G(0), G(0), G(0)]),
        ("torus", torus7, [G(1), G(2), G(1)]),
        ("RP^2", rp2, [G(1), G(0, 2), G(0)]),
        ("two circles, one point", [[1, 2], [2, 3], [1, 3], [3, 4], [4, 5], [3, 5]], [G(1), G(2)]),
    ]
    for (name, facets, expected) in cases
        @testset "$name" begin
            C = simplicial_chain_complex(facets)
            for (n, g) in enumerate(expected)
                @test homology_group(C, n - 1) == g
                @test homology_group(C, n - 1; eliminate = false) == g
                @test homology(C, n - 1).group == g
                @test homology(C, n - 1; eliminate = false).group == g
            end
            @test homology_group(C, length(expected)) == G(0)               # above the dimension
            @test homology_group(C, -1) == G(0)
            check_transforms(C, length(expected) - 1, homology(C, length(expected) - 1), Xoshiro(1))
        end
    end
    @testset "RP^2: the torsion class and its cocycle" begin
        C = simplicial_chain_complex(rp2)
        H = homology(C, 1)
        @test H.moduli == [2] && length(H.cycles) == 1
        check_transforms(C, 1, H, Xoshiro(2))
        @test cocycle(H, H.cycles[1]) == [1]
        @test cocycle(H, n_combination(2, H.cycles[1])) == [0]                         # twice the class is a boundary
    end
    @testset "torus: free classes" begin
        C = simplicial_chain_complex(torus7)
        for n in 0:2
            check_transforms(C, n, homology(C, n), Xoshiro(5 + n))
        end
    end
end

@testset "random complexes with a known Smith form" begin
    rng = Xoshiro(20261203)
    ntest = 0
    for t in 1:60
        top = rand(rng, 1:4)
        xs = [rand(rng, 0:4) for _ in 0:top]; ys = [rand(rng, 0:4) for _ in 0:top]
        diags = [[rand(rng, [1, 1, 1, 2, 3, 4, 6, 9]) for _ in 1:rand(rng, 0:min(xs[n + 1], ys[n]))] for n in 1:top]
        dims, mats, expected = random_complex_data(rng, xs, ys, diags; nops = rand(rng, [0, 5, 30]))
        C = complex_from_matrices(dims, mats)
        for n in 0:top
            got = homology_group(C, n)
            ntest += 1
            @test got == expected[n + 1]
            @test homology_group(C, n; eliminate = false) == expected[n + 1]
            t <= 25 && check_transforms(C, n, homology(C, n), rng)
            t <= 25 && @test homology(C, n; eliminate = false).group == expected[n + 1]
        end
    end
    @test ntest > 100
    @testset "dense path: no unit entries, nothing is eliminated" begin
        C = complex_from_matrices([2, 2, 1], [[2 0; 0 3], reshape([0, 0], 2, 1)]; name = "dense")
        H = homology(C, 0)
        @test H.group == G(0, 6) && H.remainder.gens == 2
        check_transforms(C, 0, H, rng)
        C2 = complex_from_matrices([2, 2], [[2 4; 6 8]]; name = "dense2")             # Smith form diag(2, 4)
        @test homology_group(C2, 0) == G(0, 2, 4) && homology(C2, 0).remainder.gens == 2
    end
    @testset "sparse path: everything is eliminated" begin
        C = complex_from_matrices([2, 2], [[1 1; 0 1]])
        H = homology(C, 0)
        @test H.group == G(0) && H.remainder.gens == 0
        @test homology_group(C, 1) == G(0)
        C3 = complex_from_matrices([1, 2, 1], [reshape([1, 1], 1, 2), reshape([1, -1], 2, 1)])
        @test homology_group(C3, 0) == G(0) && homology_group(C3, 1) == G(0) && homology_group(C3, 2) == G(0)
    end
    @testset "mixed path: units first, then a dense remainder" begin
        # d_1 = [1 0 0; 0 2 0; 0 0 3]: the unit is eliminated, Z/2 + Z/3 = Z/6 stays
        C = complex_from_matrices([3, 3], [[1 0 0; 0 2 0; 0 0 3]])
        H = homology(C, 0)
        @test H.group == G(0, 6) && H.remainder.gens == 2
        check_transforms(C, 0, H, rng)
    end
end

@testset "homology: overflow, truncation, locally effective" begin
    p, q = 2^40, 3^25                                                           # coprime: Z/p + Z/q = Z/pq, pq > typemax(Int)
    C = complex_from_matrices([2, 2], [[p 0; 0 q]])
    @test_throws OverflowError homology_group(C, 0)
    @test_throws OverflowError homology(C, 0)
    @test_throws OverflowError homology_group(C, 0; eliminate = false)

    K = simplicial_chain_complex(torus7)
    T = truncate_degree(K, 2)
    @test homology_group(T, 1) == G(2)
    @test_throws DegreeTruncationError homology_group(T, 2)                     # H_2 needs d_3
    @test_throws DegreeTruncationError homology(T, 2)
    @test homology_group(truncate_degree(K, 3), 2) == G(1)

    L = Teocalli.chain_complex(Teocalli.graded_module(Int; name = "line"), (n, g) -> Tuple{Int,Int}[])
    @test_throws ArgumentError homology_group(L, 0)                             # not effective
end
