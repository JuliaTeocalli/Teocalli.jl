# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: em_homology against theorems. Everything the results are compared with is in this file or in test/em_homology_series.jl, which share no code with src/:
#   - the mod-p Betti numbers (by the universal coefficient theorem) against the Poincare series of Serre (p = 2) and Cartan (p odd);
#   - rational homology: H~_*(K(Z/m, n); Q) = 0, H_*(K(Z, n); Q) polynomial (n even) or exterior (n odd) on one class;
#   - suspension: H~_q(K(pi, n)) = H~_{q+1}(K(pi, n + 1)) for q < 2n;
#   - splitting: K(A + B, n) = K(A, n) x K(B, n) through the Kunneth formula, written here;
#   - the checker's own closed forms (K(Z/p, 1), K(Z, 2), K(Z/2, 2), K(Z, 3)).
# A case the checker does not implement is skipped and listed at the end, not approximated.
using Test
using Teocalli
using Teocalli: em_homology, Zmod, AbelianGroup, group_from_cyclic

include(joinpath(@__DIR__, "em_homology_series.jl"))
using .EMHomologySeries

const SKIPPED = String[]

# ---- plain data from a result ---------------------------------------------------------------------------------------------------------------------------------
plain(r) = [(d.group.free_rank, copy(d.group.torsion)) for d in r.degrees]          # (free rank, invariant factors) per degree
orders_of(pi::AbelianGroup) = vcat(fill(0, pi.free_rank), pi.torsion)
primes_for(pi::AbelianGroup) = sort!(unique!(vcat([2, 3, 5, 7], [p for d in pi.torsion for p in prime_divisors(d)])))

# the mod-p Betti numbers of a computed result against the series of Serre/Cartan, for every prime in `primes_for`; a skipped case is recorded
function check_series!(pi::AbelianGroup, n::Int, r)
    N = r.maxdeg
    g = plain(r)
    ok = true
    for p in primes_for(pi)
        s = poincare_series(p, orders_of(pi), n, N)
        if s isa Skipped
            push!(SKIPPED, "K($(pi), $n) at p = $p: $(s.reason)")
            continue
        end
        b = mod_p_betti(g, p)
        b == s || (ok = false; @error "mod $p Betti numbers differ" pi n b s)
    end
    return ok
end

@testset "the series checker itself" begin
    N = 24
    ones_ = ones(Int, N + 1)
    # K(Z/p, 1) = L(p) (lens space limit): one class in every degree, mod p and for p^k
    @test poincare_series(2, [2], 1, N) == ones_ && poincare_series(3, [3], 1, N) == ones_ && poincare_series(5, [5], 1, N) == ones_
    @test poincare_series(2, [4], 1, N) == ones_ && poincare_series(3, [9], 1, N) == ones_
    # K(Z, 2) = CP^infinity; K(Z, 1) = S^1 at an odd prime
    cp = [iseven(q) ? 1 : 0 for q in 0:N]
    @test poincare_series(2, [0], 2, N) == cp && poincare_series(3, [0], 2, N) == cp && poincare_series(5, [0], 2, N) == cp
    @test poincare_series(3, [0], 1, N) == [q <= 1 ? 1 : 0 for q in 0:N]
    @test poincare_series(2, [0], 1, N) isa Skipped
    # K(Z/2, 2): the generators are Sq^I iota_2 with I = (2^j, ..., 2, 1) of degree 2^(j+1) + 1 - ... = prod over j >= 1 of 1 / (1 - t^(2^j + 1)), and iota_2 itself
    closed(degs) = (c = [q == 0 ? 1 : 0 for q in 0:N]; for d in degs, q in d:N; c[q + 1] += c[q - d + 1]; end; c)
    @test poincare_series(2, [2], 2, N) == closed([2; [2^j + 1 for j in 1:5]])
    # K(Z, 3) at 2: polynomial on Sq^I iota_3, I = (2^j, ..., 4, 2), degrees 2^j + 1 (j >= 1), i.e. 3, 5, 9, 17
    @test poincare_series(2, [0], 3, N) == closed([2^j + 1 for j in 1:5])
    # the series multiply over factors and ignore a factor prime to p
    @test poincare_series(2, [2, 3], 2, N) == poincare_series(2, [2], 2, N) && poincare_series(3, [2, 3], 2, N) == poincare_series(3, [3], 2, N)
    @test poincare_series(2, [2, 2], 1, 6) == [1, 2, 3, 4, 5, 6, 7]                    # RP^infinity x RP^infinity
    # a Z/p^k has the series of Z/p (higher Bockstein in place of the first one)
    @test poincare_series(2, [8], 3, 14) == poincare_series(2, [2], 3, 14) && poincare_series(3, [27], 3, 20) == poincare_series(3, [3], 3, 20)
    # the admissible sequences at p = 2, listed by hand for |I| <= 7: degree 0: (); 1: (1); 2: (2); 3: (3), (2,1); 4: (4), (3,1); 5: (5), (4,1); 6: (6), (5,1), (4,2); 7: (7), (6,1), (5,2), (4,2,1)
    sq = admissible_sequences(2, 7)
    @test [count(I -> I.deg == d, sq) for d in 0:7] == [1, 1, 1, 2, 2, 2, 3, 4] && length(sq) == 16
    @test count(I -> I.exc == 0, sq) == 1                                                          # only the empty sequence has excess 0
    # mod-p Betti numbers by UCT: the lens space L(4) of dimension 3 has H = Z, Z/4, 0, Z: mod 2 one class in each degree, mod 3 only in degrees 0 and 3
    @test mod_p_betti([(1, Int[]), (0, [4]), (0, Int[]), (1, Int[])], 2) == [1, 1, 1, 1] && mod_p_betti([(1, Int[]), (0, [4]), (0, Int[]), (1, Int[])], 3) == [1, 0, 0, 1]
end

@testset "em_homology against the series of Serre and Cartan" begin
    cases = [(Zmod(2), 1, 8), (Zmod(3), 1, 8), (Zmod(4), 1, 8), (Zmod(0), 1, 4), (Zmod(0), 2, 8), (Zmod(2), 2, 8), (Zmod(3), 2, 8), (Zmod(4), 2, 8), (Zmod(5), 2, 8),
             (Zmod(0), 3, 8), (Zmod(2), 3, 8), (Zmod(3), 3, 8), (AbelianGroup(1, [2]), 2, 6), (Zmod(6), 2, 8), (AbelianGroup(0, [2, 2]), 2, 6), (Zmod(0), 4, 8), (Zmod(2), 4, 8)]
    for (pi, n, N) in cases
        r = em_homology(pi, n, N; verbose = false)
        @test all(d -> d.status === :computed, r.degrees)
        @test check_series!(pi, n, r)
    end
    # a control: a wrong answer is caught (H_4(K(Z/2, 2)) = Z/4 with its summand dropped, or a torsion class moved to a free one)
    g = plain(em_homology(Zmod(2), 2, 6; verbose = false))
    bad1 = copy(g); bad1[5] = (0, Int[])
    bad2 = copy(g); bad2[5] = (1, Int[])
    good = poincare_series(2, [2], 2, 6)
    @test mod_p_betti(g, 2) == good && mod_p_betti(bad1, 2) != good && mod_p_betti(bad2, 2) != good
end

@testset "em_homology: rational homology, suspension, splitting" begin
    # rational: a finite group has no rational homology above degree 0; Z is polynomial (n even) or exterior (n odd) on one class
    for (pi, n) in ((Zmod(2), 2), (Zmod(3), 2), (Zmod(6), 2), (Zmod(4), 3), (AbelianGroup(0, [2, 4]), 1))
        g = plain(em_homology(pi, n, 8; verbose = false))
        @test g[1][1] == 1 && all(q -> g[q + 1][1] == 0, 1:8)
    end
    for n in 1:4
        g = plain(em_homology(Zmod(0), n, 9; verbose = false))
        expect = [iseven(n) ? (q % n == 0 ? 1 : 0) : (q in (0, n) ? 1 : 0) for q in 0:9]
        @test [x[1] for x in g] == expect
    end
    # suspension: H~_q(K(pi, n)) = H~_{q+1}(K(pi, n + 1)) for q < 2n
    for pi in (Zmod(0), Zmod(2), Zmod(3), Zmod(4)), n in 1:2
        a = plain(em_homology(pi, n, 2n; verbose = false)); b = plain(em_homology(pi, n + 1, 2n; verbose = false))
        @test all(q -> a[q + 1] == b[q + 2], 1:2n - 1)
    end
    # splitting: K(A + B, n) = K(A, n) x K(B, n), through the Kunneth formula of this file; Z/6 both ways, Z + Z/2, Z/2 + Z/3 + Z/4 (n = 2)
    for (A, B, whole, n, N) in ((Zmod(2), Zmod(3), Zmod(6), 2, 7), (Zmod(0), Zmod(2), AbelianGroup(1, [2]), 2, 6), (Zmod(2), Zmod(4), AbelianGroup(0, [2, 4]), 2, 6), (Zmod(2), Zmod(3), Zmod(6), 1, 6), (Zmod(3), Zmod(4), Zmod(12), 2, 7))
        HA = plain(em_homology(A, n, N; verbose = false)); HB = plain(em_homology(B, n, N; verbose = false))
        for fac in (:primary, :invariant)
            Nf = fac === :invariant && n > 1 ? min(N, 5) : N                           # the invariant split of K(Z/6, 2), K(Z/12, 2) is costly
            H = plain(em_homology(whole, n, Nf; verbose = false, factors = fac))
            @test all(q -> (H[q + 1][1], H[q + 1][2]) == kunneth_plain(HA, HB, q), 0:Nf)
        end
    end
end

@testset "skipped cases of the series checker" begin
    # the list is printed, not approximated
    @test all(s -> occursin("K(", s), SKIPPED)
    isempty(SKIPPED) || @info "em_homology_series: skipped $(length(SKIPPED)) cases" skipped = unique(SKIPPED)
    @test true
end
