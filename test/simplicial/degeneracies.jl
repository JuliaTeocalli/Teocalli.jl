# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the degeneracy encoding (an integer whose bit j stands for eta_j) against an independent model (monotone surjections).
using Test
using Teocalli
using Teocalli: AbstractSimplex, is_degenerate, mask, degeneracy_ext_int, degeneracy_int_ext, degeneracy_compose1, degeneracy_compose, dlop_degeneracy, nondegenerate, degenerate1

# model: degeneracy bit j set iff sigma(j) == sigma(j + 1) for sigma: [n] -> [m] monotone onto (n = m + popcount)
sigma_of(degeneracy, n) = (s = zeros(Int, n + 1); for j in 0:n - 1; s[j + 2] = s[j + 1] + (((degeneracy >> j) & 1) == 1 ? 0 : 1); end; s)
degeneracy_of(sigma) = sum((sigma[j + 1] == sigma[j + 2] ? 1 << j : 0 for j in 0:length(sigma) - 2); init = 0)
all_degeneracies(n) = [d for d in 0:(1 << n) - 1]                # operators on dimension n simplices: bits 0..n-1

@testset "degeneracy encoding" begin
    @testset "external form and a worked example" begin
        @test degeneracy_ext_int([2, 0]) == 5 && degeneracy_ext_int(Int[]) == 0 && degeneracy_int_ext(5) == [2, 0] && degeneracy_int_ext(0) == Int[]
        @test all(d -> degeneracy_ext_int(degeneracy_int_ext(d)) == d, 0:2^10 - 1)
        @test_throws ArgumentError degeneracy_ext_int([0, 2])
        @test_throws ArgumentError degeneracy_ext_int([1, 1])
        @test mask(0) == 0 && mask(3) == 7
        # d_0 .. d_4 of eta_2 eta_0 (a 4-simplex over a 2-simplex): operators 2, 2, 1, 1, and 5 with residual index 2
        @test [dlop_degeneracy(i, 5) for i in 0:4] == [(2, nothing), (2, nothing), (1, nothing), (1, nothing), (5, 2)]
    end

    @testset "faces against the surjection model, n <= 7" begin
        bad = 0; total = 0
        for n in 1:7, d in all_degeneracies(n), i in 0:n
            sigma = sigma_of(d, n); m = sigma[end]
            tau = [sigma[j < i ? j + 1 : j + 2] for j in 0:n - 1]            # sigma o delta_i: [n-1] -> [m]
            new, res = dlop_degeneracy(i, d)
            total += 1
            if length(unique(tau)) == m + 1                                   # still onto: a degeneracy of the same generator
                (res === nothing && new == degeneracy_of(tau)) || (bad += 1)
            else                                                              # misses one value v: delta_v of sigma'
                v = first(setdiff(0:m, tau))
                taup = [t > v ? t - 1 : t for t in tau]
                (res == v && new == degeneracy_of(taup)) || (bad += 1)
            end
        end
        @test total > 1000 && bad == 0
    end

    @testset "composition against the surjection model" begin
        # the degeneracy d1 applied to a simplex of dimension n: d1 has k bits, sigma1: [n + k] -> [n], and sigma2: [n] -> [m] from the operator d2
        bad = 0; total = 0
        for n in 0:5, d2 in all_degeneracies(n), k in 0:4, d1 in all_degeneracies(n + k)
            count_ones(d1) == k || continue
            sigma2 = sigma_of(d2, n); sigma1 = sigma_of(d1, n + k)
            total += 1
            degeneracy_compose(d1, d2) == degeneracy_of([sigma2[s + 1] for s in sigma1]) || (bad += 1)
        end
        @test total > 1000 && bad == 0
        @test degeneracy_compose(0, 5) == 5 && degeneracy_compose(5, 0) == 5
        # eta_i o degeneracy is degeneracy_compose with a single degeneracy
        @test all(degeneracy_compose1(i, d) == degeneracy_compose(1 << i, d) for n in 0:6 for d in all_degeneracies(n) for i in 0:n)
    end

    @testset "abstract simplices" begin
        a = AbstractSimplex(0, :x); b = AbstractSimplex(degeneracy_ext_int([2, 0]), :x)
        @test !is_degenerate(a) && is_degenerate(b)
        @test nondegenerate(3, b) == AbstractSimplex(degeneracy_compose(3, 5), :x) && degenerate1(1, a) == AbstractSimplex(2, :x)
        @test hash(AbstractSimplex(5, :x)) == hash(b) && b == AbstractSimplex(5, :x)
    end
end
