# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: eilenberg_moore_pages: E^r of Omega S^n (E^1 = E^infinity, Z at (-k, nk)), Omega(S^2 x S^2) (d^1 from the coproduct, E^2 = E^infinity), the assembly of E^infinity to
# loop_homology, the theorems of a spectral sequence (convergence_failures), the coefficient widths and the overflow path, stops, the canonical form and its independence of the workers, the batch job.
using Test
using Teocalli
using Teocalli: eilenberg_moore_pages, loop_homology, loop_space, Space, sphere, sphere_wedge, ×, AbelianGroup, ExecutionConfig, to_dict, canonical_json, INJECT_OVERFLOW, spectral_sequence_group,
    request_cancel!, clear_cancel!, eilenberg_moore_outcome, tors_order
using Teocalli.Batch: Job, ConstructorInput, job_id, execute_job!, read_record

const Z0 = AbelianGroup(0, Int[])
const Z1 = AbelianGroup(1, Int[])
zr(k) = AbelianGroup(k, Int[])
# E^infinity of the total degree n assembled: free ranks add, torsion orders multiply
assembled(r, n) = (cs = [c for c in r.einf if c.p + c.q == n]; (sum(c -> c.group.free_rank, cs), prod(c -> tors_order(c.group), cs)))

@testset "eilenberg_moore_pages: spheres" begin
    for n in (2, 3, 4)
        N = n == 4 ? 6 : 6
        r = eilenberg_moore_pages(sphere(n), N; verbose = false)
        # E^1 = Cobar(H(S^n)) = the words in one letter of degree n - 1: Z at (-k, nk), and nothing else; no differential
        @test r.converged == 1 && length(r.pages) == 1
        @test all(c -> c.group == ((c.q == -n * c.p && (n - 1) * (-c.p) == c.p + c.q) ? Z1 : Z0), r.pages[1])
        @test all(c -> c.dr === nothing || c.dr_rank == 0, r.pages[1])
        @test [assembled(r, k) for k in 0:N] == [(h.free_rank, tors_order(h)) for h in r.homology]
        @test r.homology == [d.group for d in loop_homology(sphere(n), N; verbose = false).degrees]
        @test all(==("pass"), values(r.checks["assembly"])) && length(r.checks["assembly"]) == N + 1
        @test eilenberg_moore_outcome(r) == "complete"
    end
    r = eilenberg_moore_pages(sphere(3), 4; verbose = false)
    @test spectral_sequence_group(r, 1, -2, 6) == Z1 && spectral_sequence_group(r, :infinity, -1, 3) == Z1 && spectral_sequence_group(r, 1, -1, 2) == Z0
    @test_throws ArgumentError spectral_sequence_group(r, 2, 0, 0)          # page 2 not computed (converged at 1)
    @test length(eilenberg_moore_pages(sphere(3), 4; rmax = 3, verbose = false).pages) == 3
end

@testset "eilenberg_moore_pages: S^2 x S^2 and the wedge" begin
    X = Space(sphere(2)) × Space(sphere(2))
    r = eilenberg_moore_pages(X, 4; verbose = false)
    # E^1: words in letters of degrees 1, 1, 3 (H~ = Z^2 in degree 2, Z in degree 4); d^1 of the degree-3 letter is the reduced coproduct x|y + y|x (up to sign), of rank 1
    @test spectral_sequence_group(r, 1, -1, 2) == zr(2) && spectral_sequence_group(r, 1, -3, 6) == zr(8) && spectral_sequence_group(r, 1, -1, 4) == Z1
    c = only(filter(c -> (c.p, c.q) == (-1, 4), r.pages[1]))
    @test c.dr_rank == 1 && c.dr[1] == Z0
    # E^2 = E^infinity = Kunneth of H(Omega S^2) x H(Omega S^2): Z^(n+1) on the diagonal p = -n
    @test r.converged == 2 && all(c -> c.group == (c.p == -(c.p + c.q) ? zr(c.p + c.q + 1) : Z0), r.einf)
    @test r.homology == [zr(n + 1) for n in 0:4] == [d.group for d in loop_homology(X, 4; verbose = false).degrees]
    # Omega(S^2 v S^2) = Omega Sigma(S^1 v S^1): the tensor algebra on two letters of degree 1, E^1 = E^infinity
    w = eilenberg_moore_pages(sphere_wedge(2, 2), 4; verbose = false)
    @test w.converged == 1 && w.homology == [zr(2^n) for n in 0:4]
    # Omega^2 S^3 through loop_space: E^infinity assembles to its homology (Z, Z, Z/2, Z/2)
    L = eilenberg_moore_pages(loop_space(Space(sphere(3))), 3; verbose = false)
    @test L.homology == [Z1, Z1, AbelianGroup(0, [2]), AbelianGroup(0, [2])] && all(==("pass"), values(L.checks["assembly"]))
end

@testset "eilenberg_moore_pages: widths, overflow, stops, canonical form, batch" begin
    # an overflow in Int is retried in Int128 and noted; in every width each cell is :overflow and the run goes on to the end
    r = Base.ScopedValues.with(() -> eilenberg_moore_pages(sphere(3), 4; verbose = false), INJECT_OVERFLOW => (Int,))
    @test all(c -> c.status === :computed, r.pages[1]) && any(c -> c.coefficients === :Int128, r.pages[1]) && r.homology == [Z1, Z0, Z1, Z0, Z1]
    r = Base.ScopedValues.with(() -> eilenberg_moore_pages(sphere(3), 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
    # (a cell with no generators needs no linear algebra and is the zero group)
    @test all(c -> c.status === :overflow || (c.status === :computed && c.group == Z0), r.einf) && count(c -> c.status === :overflow, r.einf) >= 3
    @test length(r.pages) >= 1 && eilenberg_moore_outcome(r) == "overflow" && r.stop["status"] == "overflow"
    @test occursin("overflow", first(c for c in r.einf if c.status === :overflow).reason)
    # a memory stop is at a check point: the cells after it are not computed
    r = eilenberg_moore_pages(Space(sphere(2)) × Space(sphere(2)), 6; verbose = false, exec = ExecutionConfig(memory = 64 * 2^20))
    @test eilenberg_moore_outcome(r) == "over_budget(memory)"
    @test r.stop["status"] == "over_budget" && r.stop["limit"] == "memory" && all(isnothing, r.homology)
    @test all(c -> c.status in (:over_budget, :not_computed), Iterators.flatten((r.einf, Iterators.flatten(r.pages))))
    # the canonical form does not depend on the workers
    X = Space(sphere(2)) × Space(sphere(2))
    a = eilenberg_moore_pages(X, 3; verbose = false, exec = ExecutionConfig(workers = 1))
    b = eilenberg_moore_pages(X, 3; verbose = false, exec = ExecutionConfig(workers = 4))
    @test canonical_json(to_dict(a)) == canonical_json(to_dict(b))
    d = to_dict(a)
    @test d["schema"] == "teocalli-eilenberg-moore-pages/1" && !haskey(d, "provenance") && d["pages"]["1"]["-1,4"]["d"]["rank_q"] == 1 && d["einf"]["-2,4"]["group"] == Dict("free_rank" => 3, "torsion" => Int[])
    @test to_dict(a; run = true)["schema"] == "teocalli-eilenberg-moore-pages-run/1"
    txt = sprint(show, MIME"text/plain"(), a)
    @test occursin("Eilenberg-Moore spectral sequence of Ω S^2 × S^2", txt) && occursin("E^infinity assembles to H_n: yes", txt) && occursin("d^1 nonzero from: (-1,4)", txt)
    @test_throws ArgumentError eilenberg_moore_pages(sphere(1), 3)
    @test_throws ArgumentError eilenberg_moore_pages(sphere(3), 3; rmax = 0)
    mktempdir() do root
        job = Job(ConstructorInput(:sphere, [3]), :eilenberg_moore_pages; maxdeg = 4)
        id = job_id(job)
        @test execute_job!(root, job, id, 1, "here", ExecutionConfig()).outcome == "complete"
        @test canonical_json(read_record(root, id)["result"]) == canonical_json(to_dict(eilenberg_moore_pages(sphere(3), 4; verbose = false)))
        @test_throws ArgumentError Job(ConstructorInput(:abelian_group, [1]), :eilenberg_moore_pages; maxdeg = 3)
    end
end

@testset "eilenberg_moore_pages: to_dict bytes pinned across the shared core" begin
    # the hashes of the canonical JSON are pinned: a change to the spectral-sequence core shared with serre_pages (src/SpectralPages.jl) must not change a byte
    h(r) = bytes2hex(Teocalli.SHA.sha256(canonical_json(to_dict(r))))
    @test h(eilenberg_moore_pages(sphere(3), 4; verbose = false)) == "1a1676c354d38b40785583146653edb6b4602c339e85676f5a19f7ca77d8565c"
    @test h(eilenberg_moore_pages(Space(sphere(2)) × Space(sphere(2)), 3; verbose = false)) == "c67032ee70b978b439ad949b1728610f3d94b570e75bdc27a57fb07520610124"
    @test h(eilenberg_moore_pages(sphere(3), 4; rmax = 3, verbose = false)) == "e3a93099c640bb67470f9baa67f8e0c90975bade6bef693d976ecefdf0a3bc1f"
    @test h(Base.ScopedValues.with(() -> eilenberg_moore_pages(sphere(3), 4; verbose = false), INJECT_OVERFLOW => (Int,))) == "626b819f6ca901e6df9eeea11dac686372fdebcc76d9d392f98bdbb194b0e911"
    @test h(Base.ScopedValues.with(() -> eilenberg_moore_pages(sphere(3), 3; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))) == "7b5fb16c69f4dad1df7ee440708855eadf6a65d92bc4e0a71b72c2adefe7eeef"
end
