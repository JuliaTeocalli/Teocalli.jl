# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: graded modules, chain complexes, morphisms, elementary operations.
using Test
using Random
using Teocalli
using Teocalli: Combination, zero_combination, term_combination, add_combinations, subtract_combinations, negate_combination, n_combination, terms, check_combination,
    graded_module, chain_complex, complex_from_matrices, interner, basis, generator_count, make_combination, generator_terms, differential_of_generator, differential_of_combination,
    dmatrix, check_dd, truncate_degree, DegreeTruncationError, is_effective, memo_size, build_morphism, apply, apply_to_generator, differential,
    z_chain_complex, zero_morphism, identity_morphism, negate, n_morphism, compose, morphism_add, morphism_subtract, change_source_target, clear_memo!, NO_MAXDEG
include("helpers.jl")

randc(rng, C, n) = (N = generator_count(C, n); ids = Int32[i for i in 1:N if rand(rng) < 0.5]; Combination(n, ids, [rand(rng, [-3:-1; 1:3]) for _ in ids]))

@testset "graded modules and complexes" begin
    rng = Xoshiro(7)
    dims, mats, _ = random_complex_data(rng, [2, 3, 2, 1], [2, 2, 3, 2], [[1, 2], [1, 3], [2]])
    C = complex_from_matrices(dims, mats; name = "rand")
    @test is_effective(C) && check_dd(C, 3)
    @test [generator_count(C, n) for n in -1:5] == [0; dims; 0; 0]
    @test basis(C, 2) == collect(1:dims[3]) && basis(C, -3) == Int[]
    @test all(Matrix(dmatrix(C, n)) == mats[n] for n in 1:3)
    @test size(dmatrix(C, 0)) == (0, dims[1]) && size(dmatrix(C, 4)) == (dims[4], 0)

    @testset "differential memo" begin
        D = complex_from_matrices(dims, mats)
        c0 = differential_of_generator(D, 2, 1)
        @test (D.memo.hits, D.memo.misses) == (0, 1)
        @test differential_of_generator(D, 2, 1) == c0 && (D.memo.hits, D.memo.misses) == (1, 1)     # equal: a stored result is packed, a hit builds a new combination
        @test [(i, k) for (i, k) in terms(c0)] == [(i, mats[2][i, 1]) for i in 1:size(mats[2], 1) if mats[2][i, 1] != 0]
        x = randc(rng, D, 3)
        @test differential_of_combination(D, differential_of_combination(D, x)) == zero_combination(1)
        @test iszero(differential_of_generator(D, 0, 1)) && differential_of_generator(D, 0, 1).degree == -1
    end

    @testset "truncation" begin
        T = truncate_degree(C, 2)
        @test T.maxdeg == 2 && generator_count(T, 2) == dims[3]
        @test_throws DegreeTruncationError generator_count(T, 3)
        @test_throws DegreeTruncationError dmatrix(T, 3)
        @test_throws DegreeTruncationError differential_of_generator(T, 3, 1)
        @test T.graded_module === C.graded_module && T.memo === C.memo
        @test_throws DegreeTruncationError apply(differential(T), term_combination(3, 1))
        @test differential(T).maxdeg == 2
        @test differential(C).maxdeg == C.maxdeg == NO_MAXDEG
        M = graded_module(Int; basis = n -> 1:2, maxdeg = 1)
        @test_throws DegreeTruncationError interner(M, 2)
        @test_throws ArgumentError chain_complex(M, (n, g) -> Tuple{Int,Int}[]; maxdeg = 5)
    end

    @testset "locally effective complex" begin
        # generators: integers; d_1(g) = g - (g+1) in degree 0; nothing above
        M = graded_module(Int; name = "line")
        L = chain_complex(M, (n, g) -> n == 1 ? [(g, 1), (g + 1, -1)] : Tuple{Int,Int}[]; name = "line")
        @test !is_effective(L)
        @test_throws ArgumentError generator_count(L, 1)
        @test_throws ArgumentError basis(L, 1)
        @test_throws ArgumentError dmatrix(L, 1)
        c = make_combination(L, 1, [(5, 2), (3, -1)])          # ids by first appearance: 5 -> 1, 3 -> 2
        @test c.ids == Int32[1, 2] && c.coefficients == [2, -1]
        @test generator_terms(L, c) == [(5, 2), (3, -1)]
        dc = differential_of_combination(L, c)
        @test dc.degree == 0 && sort(generator_terms(L, dc)) == sort([(5, 2), (6, -2), (3, -1), (4, 1)])
        @test differential_of_combination(L, make_combination(L, 2, Tuple{Int,Int}[(1, 1)])) == zero_combination(1)
    end

    @testset "effective module refuses a foreign differential value" begin
        M = graded_module(Int; basis = n -> 1:2)
        Bad = chain_complex(M, (n, g) -> [(7, 1)])
        @test_throws ArgumentError differential_of_generator(Bad, 1, 1)
    end

    @testset "basis order follows lt" begin
        M = graded_module(Int; basis = n -> [3, 1, 2], lt = >)
        @test basis(M, 0) == [3, 2, 1] && Teocalli.intern!(interner(M, 0), 3) == 1
        @test_throws ArgumentError interner(graded_module(Int; basis = n -> [1, 1]), 0)
    end
end

@testset "morphisms and elementary operations" begin
    rng = Xoshiro(11)
    dims, mats, _ = random_complex_data(rng, [2, 3, 2, 1], [2, 2, 3, 2], [[1, 2], [1, 3], [2]])
    C = complex_from_matrices(dims, mats)
    cs = [randc(rng, C, n) for n in 1:3 for _ in 1:5]
    d = differential(C)

    @test all(apply(d, c) == differential_of_combination(C, c) for c in cs)
    @test all(iszero(apply(compose(d, d), c)) for c in cs)
    @test compose(d, d).strategy === :generator && compose(d, d).degree == -2
    @test compose(C, C).source === C

    id = identity_morphism(C); z = zero_morphism(C); dd = zero_morphism(C; degree = -2)
    @test all(apply(id, c) == c && iszero(apply(z, c)) for c in cs)
    @test apply(dd, cs[1]).degree == cs[1].degree - 2
    @test compose(id, d) === d && compose(d, id) === d
    @test compose(z, d).origin[1] === :zero_morphism && compose(d, z).degree == -1
    zd = zero_morphism(C; degree = -1)
    @test morphism_add(zd, d) === d && morphism_add(d, zd) === d && morphism_subtract(d, zd) === d
    @test apply(morphism_subtract(zd, d), cs[1]) == negate_combination(differential_of_combination(C, cs[1]))

    twoD = n_morphism(2, d)
    @test all(apply(twoD, c) == n_combination(2, differential_of_combination(C, c)) for c in cs)
    @test all(apply(morphism_add(d, twoD), c) == n_combination(3, differential_of_combination(C, c)) for c in cs)
    @test all(apply(morphism_subtract(twoD, d), c) == differential_of_combination(C, c) for c in cs)
    @test all(apply(morphism_subtract(d, d), c) |> iszero for c in cs)
    @test all(apply(negate(d), c) == negate_combination(differential_of_combination(C, c)) for c in cs)
    @test iszero(apply(n_morphism(0, d), cs[1])) && n_morphism(1, d) === d
    @test all(apply(morphism_add(id, id), c) == n_combination(2, c) for c in cs)
    @test all(apply(compose(morphism_add(id, id), id), c) == n_combination(2, c) for c in cs)

    @testset "strategy rule" begin
        @test compose(d, d).strategy === :generator
        @test compose(d, twoD).strategy === :combination && compose(twoD, d).strategy === :combination
        @test compose(d, d; strategy = :combination).strategy === :combination
        @test morphism_add(d, d).strategy === :generator && morphism_subtract(d, d).strategy === :generator
        @test morphism_add(id, id).strategy === :combination            # an identity operand forces :combination
        @test morphism_add(d, n_morphism(2, d)).strategy === :combination
        @test z.strategy === :combination && id.strategy === :combination && negate(d).strategy === :combination
    end

    @testset "memoisation: once per generator for :generator, never for :combination" begin
        calls = Ref(0)
        f = build_morphism(C, C, 0, (n, id) -> (calls[] += 1; term_combination(n, id, 2)); strategy = :generator, name = "f")
        g = build_morphism(C, C, 0, c -> (calls[] += 1; n_combination(2, c)); strategy = :combination, name = "g")
        c = Combination(2, Int32[1, 2], [1, 1])
        apply(f, c); apply(f, c); apply_to_generator(f, 2, 1)
        @test calls[] == 2 && memo_size(f.memo) == 2 && f.memo.hits == 3
        calls[] = 0
        apply(g, c); apply(g, c)
        @test calls[] == 2 && memo_size(g.memo) == 0
        clear_memo!(f)
        @test memo_size(f.memo) == 0
        h = compose(f, f)                                      # :generator composite of :generator morphisms
        calls[] = 0
        apply(h, c)
        @test calls[] == 2                                  # f on generators 1, 2; f on their images is cached by then
        apply(h, c)
        @test calls[] == 2 && memo_size(h.memo) == 2
        # wrong result degree is caught
        bad = build_morphism(C, C, 0, (n, id) -> term_combination(n + 1, id); strategy = :generator)
        @test_throws ErrorException apply_to_generator(bad, 1, 1)
    end

    @testset "graded modules must agree" begin
        C2 = complex_from_matrices(dims, mats)
        @test_throws ArgumentError compose(d, differential(C2))
        @test_throws ArgumentError morphism_add(d, differential(C2))
        @test_throws ArgumentError morphism_subtract(d, differential(C2))
        @test_throws ArgumentError morphism_add(d, id)           # degrees -1 and 0
        T = truncate_degree(C, 3)
        @test compose(differential(T), d).source === C                   # same graded module: allowed
        m = change_source_target(d, T, T)
        @test m.source === T && m.strategy === d.strategy && memo_size(m.memo) == 0
        @test apply(m, cs[1]) == apply(d, cs[1])
    end

    @testset "the unit complex" begin
        Z = z_chain_complex()
        @test basis(Z, 0) == [:z_generator] && generator_count(Z, 1) == 0 && generator_count(Z, -1) == 0
        @test size(dmatrix(Z, 1)) == (1, 0)
    end
end

@testset "no clock in the algebra core" begin
    # The algebra core never reads a clock: uncached evaluations are not timed, so a computation does not depend on the run.
    banned = [r"\btime_ns\b", r"\btime\(\)", r"@elapsed", r"@time\b", r"@timed", r"\bnow\(\)", r"\bDates\b", r"\bgettimeofday\b", r"\bget_internal_run_time\b"]
    dir = joinpath(@__DIR__, "..", "..", "src", "Algebra")
    files = filter(f -> endswith(f, ".jl"), readdir(dir; join = true))
    @test !isempty(files)
    for f in files, line in eachline(f)
        startswith(strip(line), "#") && continue
        @test !any(b -> occursin(b, line), banned)
    end
end
