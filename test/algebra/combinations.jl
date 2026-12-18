# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: combinations, interning, memo tables.
using Test
using Random
using Teocalli
using Teocalli: Combination, zero_combination, term_combination, combination_from_terms, check_combination, coeff, negate_combination, n_combination, add_combinations, subtract_combinations,
    lincomb, add_combinations!, terms, Interner, intern!, generator, MemoTable, memo_get, memo_put!, memo_size, clear_memo!

# dense vector (length N) of a combination, and a random combination of degree d with ids in 1:N
dense(c::Combination, N) = (v = zeros(Int, N); for (i, k) in terms(c); v[i] = k; end; v)
function randcmbn(rng, d, N; density = 0.4, range = -5:5)
    ids = Int32[i for i in 1:N if rand(rng) < density]
    cf = [rand(rng, range) for _ in ids]
    keep = findall(!iszero, cf)
    return Combination(d, ids[keep], cf[keep])
end

@testset "combinations" begin
    rng = Xoshiro(20261202)
    N = 30
    @testset "constructors and invariants" begin
        z = zero_combination(3)
        @test iszero(z) && length(z) == 0 && z.degree == 3
        @test term_combination(2, 5, 7) == Combination(2, Int32[5], [7])
        @test iszero(term_combination(2, 5, 0))
        c = combination_from_terms(1, [5, 2, 5, 9, 2], [1, 3, 2, 4, -3])
        @test c == Combination(1, Int32[5, 9], [3, 4])         # 2 cancelled, 5 combined, sorted
        @test check_combination(c) === c
        @test_throws ArgumentError check_combination(Combination(1, Int32[2, 1], [1, 1]))
        @test_throws ArgumentError check_combination(Combination(1, Int32[1, 1], [1, 1]))
        @test_throws ArgumentError check_combination(Combination(1, Int32[1, 2], [1, 0]))
        @test_throws ArgumentError Combination(1, Int32[1, 2], [1])          # ids and coefficients of different lengths (the @inbounds merge relies on equal lengths)
        @test Combination(Int32(1), [1, 2], [3, 4]) == Combination(1, Int32[1, 2], [3, 4])   # the converting constructor
        @test coeff(c, 5) == 3 && coeff(c, 9) == 4 && coeff(c, 6) == 0
        @test hash(c) == hash(Combination(1, Int32[5, 9], [3, 4]))
    end
    @testset "add, subtract, negate, n_combination against dense vectors" begin
        for _ in 1:200
            a = randcmbn(rng, 4, N); b = randcmbn(rng, 4, N); k = rand(rng, -4:4)
            @test dense(add_combinations(a, b), N) == dense(a, N) + dense(b, N)
            @test dense(subtract_combinations(a, b), N) == dense(a, N) - dense(b, N)
            @test dense(negate_combination(a), N) == -dense(a, N)
            @test dense(n_combination(k, a), N) == k * dense(a, N)
            for c in (add_combinations(a, b), subtract_combinations(a, b), negate_combination(a), n_combination(k, a))
                check_combination(c)
            end
            @test iszero(subtract_combinations(a, a))
        end
        @test_throws ArgumentError add_combinations(zero_combination(1), zero_combination(2))
        @test_throws ArgumentError subtract_combinations(term_combination(1, 1), term_combination(2, 1))
    end
    @testset "lincomb and add_combinations!" begin
        for _ in 1:100
            cs = [randcmbn(rng, 2, N) for _ in 1:rand(rng, 0:6)]
            ns = [rand(rng, -3:3) for _ in cs]
            expect = sum((n * dense(c, N) for (c, n) in zip(cs, ns)); init = zeros(Int, N))
            r = lincomb(2, cs, ns)
            @test dense(r, N) == expect && r.degree == 2
            check_combination(r)
            @test dense(add_combinations!(2, cs), N) == sum((dense(c, N) for c in cs); init = zeros(Int, N))
        end
        @test iszero(lincomb(5, Combination[], Int[]))
        @test_throws ArgumentError lincomb(3, [zero_combination(2)], [1])
    end
    @testset "overflow is an error, never a wraparound" begin
        big = term_combination(0, 1, typemax(Int))
        @test_throws OverflowError add_combinations(big, big)
        @test_throws OverflowError subtract_combinations(term_combination(0, 1, typemin(Int) + 1), term_combination(0, 1, 2))
        @test_throws OverflowError n_combination(2, big)
        @test_throws OverflowError negate_combination(term_combination(0, 1, typemin(Int)))
        @test_throws OverflowError lincomb(0, [big, big], [1, 1])
        @test_throws OverflowError combination_from_terms(0, [1, 1], [typemax(Int), 1])
    end
end

@testset "interning" begin
    I = Interner{Tuple{Int32,Int32}}()
    a = intern!(I, (Int32(3), Int32(1))); b = intern!(I, (Int32(1), Int32(2)))
    @test (a, b) == (1, 2)
    @test intern!(I, (Int32(3), Int32(1))) == 1                  # round trip
    @test generator(I, 2) == (Int32(1), Int32(2)) && length(I) == 2
    C = Interner{Int}(; closed = true)
    @test_throws ArgumentError intern!(C, 5)                      # a closed interner refuses foreign values
end

@testset "memo table" begin
    m = MemoTable()
    @test memo_get(m, 3, 2) === nothing
    c = term_combination(2, 1, 4)
    memo_put!(m, 3, 5, c)
    @test memo_get(m, 3, 5) == c
    @test memo_get(m, 3, 2) === nothing && memo_get(m, 3, 99) === nothing
    @test memo_get(m, -1, 1) === nothing                          # any degree, also negative
    @test_throws BoundsError memo_get(m, 3, 0)                     # ids start at 1: no unchecked access below 1
    @test_throws BoundsError memo_put!(m, 3, 0, c)
    memo_put!(m, -1, 1, zero_combination(-2))
    @test memo_size(m) == 2
    @test (m.hits, m.misses) == (1, 4)
    clear_memo!(m)
    @test memo_size(m) == 0 && (m.hits, m.misses) == (0, 0)
end
