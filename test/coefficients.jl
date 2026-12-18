# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the width of the linear-algebra layer: Int first, Int128 then BigInt after an overflow; the status :overflow outside the layer.
using Test
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, homology, homology_group, dmatrix, sphere, homotopy_groups, homotopy_group, homotopy_dict, filtered_complex, spectral_sequence_group,
    widen_retry, generator_count, terms, COEFFS, INJECT_OVERFLOW, ACTIVE_WIDTH, COEFF_TYPES, NarrowOverflow, narrow_int, SparseMatrix, eliminate!, EliminationStep, add_combinations, term_combination
using Random: Xoshiro
using SparseArrays
import JSON3

# a random integer matrix whose entries are +-1 or large: unit pivots exist and the fill-in overflows Int
function big_matrix(rng, m, n; hi = 2^30, density = 0.5)
    M = zeros(Int, m, n)
    for i in 1:m, j in 1:n
        rand(rng) < density || continue
        M[i, j] = rand(rng) < 0.4 ? rand(rng, (-1, 1)) : rand(rng, -hi:hi)
    end
    return M
end

@testset "coefficients: the width of the linear algebra" begin
    @testset "widen_retry" begin
        w = Threads.Atomic{Int}(1)
        seen = DataType[]
        r = Base.ScopedValues.with(ACTIVE_WIDTH => w) do
            widen_retry(T -> (push!(seen, T); T === Int ? throw(OverflowError("x")) : T))
        end
        @test r === Int128 && seen == [Int, Int128] && w[] == 2
        seen = DataType[]
        r = Base.ScopedValues.with(ACTIVE_WIDTH => w) do
            widen_retry(T -> (push!(seen, T); T === BigInt ? T : throw(OverflowError("x"))))
        end
        @test r === BigInt && seen == [Int, Int128, BigInt] && w[] == 3
        @test_throws OverflowError widen_retry(T -> throw(OverflowError("always")))
        n = Ref(0)
        @test_throws OverflowError widen_retry(T -> (n[] += 1; throw(NarrowOverflow("too wide"))))      # no retry for a result that cannot be stored
        @test n[] == 1
        @test narrow_int(5, "x") == 5 && narrow_int(big(5), "x") === 5 && narrow_int(Int128(2)^40, "x") == 2^40
        @test_throws NarrowOverflow narrow_int(Int128(2)^70, "x")
        @test_throws NarrowOverflow narrow_int(big(2)^70, "x")
        @test COEFFS[] === Int && isempty(INJECT_OVERFLOW[])
    end

    @testset "a natural overflow of Int: the same answer in Int128 or BigInt" begin
        rng = Xoshiro(124)
        found = Dict(:H0 => 0, :top => 0)
        for trial in 1:400
            m, n = rand(rng, 4:7), rand(rng, 4:7)
            for kind in (:H0, :top)
                M = big_matrix(rng, m, n)
                C = kind === :H0 ? complex_from_matrices([m, n], [M]) : complex_from_matrices([m, n, 0], [M, zeros(Int, n, 0)])
                deg = kind === :H0 ? 0 : 1
                H = try homology(C, deg) catch e; e isa OverflowError ? nothing : rethrow() end
                H === nothing && continue                                                    # an invariant factor beyond Int: not the case under test
                H.coefficients === :Int && continue
                found[kind] += 1
                Hb = Base.ScopedValues.with(() -> homology(C, deg), COEFFS => BigInt)
                @test H.group == Hb.group && H.moduli == Hb.moduli && Hb.coefficients === :BigInt
                @test H.cycles == Hb.cycles && [c.vals for c in H.cocycles] == [c.vals for c in Hb.cocycles]
                @test homology_group(C, deg) == H.group
                D = Matrix(dmatrix(C, deg))                                                    # d_deg: C_deg -> C_{deg-1} (empty for deg = 0)
                for z in H.cycles
                    v = zeros(Int, generator_count(C, deg)); for (i, c) in terms(z); v[i] = c; end                      # a cycle: d z = 0 (for H_0 the differential into degree -1 is empty)
                    deg == 0 || @test all(iszero, D * v)
                end
                if kind === :H0
                    for phi in H.cocycles, j in 1:n                                            # a cocycle vanishes on boundaries (mod its modulus)
                        s = sum(phi.vals[i] * M[i, j] for i in 1:m; init = 0)
                        @test phi.modulus == 0 ? s == 0 : mod(s, phi.modulus) == 0
                    end
                end
            end
            found[:H0] >= 2 && found[:top] >= 2 && break
        end
        @test found[:H0] >= 1 && found[:top] >= 1
    end

    @testset "injected overflow: the retry gives the same homology" begin
        rng = Xoshiro(7)
        C = complex_from_matrices([4, 5, 4], [rand(rng, -3:3, 4, 5), zeros(Int, 5, 4)])
        H = homology(C, 1)
        @test H.coefficients === :Int
        H2 = Base.ScopedValues.with(() -> homology(C, 1), INJECT_OVERFLOW => (Int,))
        @test H2.coefficients === :Int128 && H2.group == H.group && H2.moduli == H.moduli && H2.cycles == H.cycles
        @test [c.vals for c in H2.cocycles] == [c.vals for c in H.cocycles]
        H3 = Base.ScopedValues.with(() -> homology(C, 1), INJECT_OVERFLOW => (Int, Int128))
        @test H3.coefficients === :BigInt && H3.group == H.group && H3.cycles == H.cycles
        @test_throws OverflowError Base.ScopedValues.with(() -> homology(C, 1), INJECT_OVERFLOW => (Int, Int128, BigInt))
        @test Base.ScopedValues.with(() -> homology_group(C, 1), INJECT_OVERFLOW => (Int,)) == H.group
        @test Base.ScopedValues.with(() -> homology(C, 1; eliminate = false), INJECT_OVERFLOW => (Int,)).group == H.group
        # a group that does not fit in Int is an OverflowError whatever the width, tried once
        p, q = 2^40, 3^25
        Cb = complex_from_matrices([2, 2], [[p 0; 0 q]])
        w = Threads.Atomic{Int}(1)
        @test_throws OverflowError Base.ScopedValues.with(() -> homology(Cb, 0), ACTIVE_WIDTH => w)
        @test w[] == 1
    end

    @testset "Int128 and BigInt matrices in the elimination" begin
        rng = Xoshiro(3)
        for T in (Int, Int128, BigInt)
            M = sparse(big_matrix(rng, 6, 6; hi = 5))
            A = SparseMatrix{T}(M); B = SparseMatrix{T}(sparse(zeros(Int, 6, 3)))
            alive, steps = eliminate!(A, B)
            @test length(alive) == 6 && all(st -> st isa EliminationStep{T}, steps)
        end
        # an Int overflow in the elimination itself: [[1, a], [a, 1]] has the unit pivot 1 and the fill-in 1 - a^2, beyond Int for a = 2^32
        a = 2^32
        empty = sparse(zeros(Int, 2, 0))
        @test_throws OverflowError eliminate!(SparseMatrix{Int}(sparse([1 a; a 1])), SparseMatrix{Int}(empty))
        alive, steps = eliminate!(SparseMatrix{Int128}(sparse([1 a; a 1])), SparseMatrix{Int128}(empty))
        @test count(alive) == 0 || count(alive) == 1
        alive, steps = eliminate!(SparseMatrix{BigInt}(sparse([1 a; a 1])), SparseMatrix{BigInt}(empty))
        @test count(alive) <= 1
    end

    @testset "homotopy_groups under an injected overflow" begin
        plain = homotopy_groups(sphere(3), 5; verbose = false)
        @test all(d -> d.coefficients === :Int, plain.degrees)
        r = Base.ScopedValues.with(() -> homotopy_groups(sphere(3), 5; verbose = false), INJECT_OVERFLOW => (Int,))
        @test [homotopy_group(r, k) for k in 2:5] == [homotopy_group(plain, k) for k in 2:5]
        @test all(d -> d.status === :computed && d.coefficients === :Int128, r.degrees)
        @test [d.record.cocycle_hash for d in r.degrees] == [d.record.cocycle_hash for d in plain.degrees]
        @test [d.homology.cycles for d in r.degrees] == [d.homology.cycles for d in plain.degrees]
        j = JSON3.read(JSON3.write(homotopy_dict(r)))
        @test j[:degrees][Symbol("3")][:coefficients] == "Int128" && JSON3.read(JSON3.write(homotopy_dict(plain)))[:degrees][Symbol("3")][:coefficients] == "Int"
        # BigInt too
        r3 = Base.ScopedValues.with(() -> homotopy_groups(sphere(3), 4; verbose = false), INJECT_OVERFLOW => (Int, Int128))
        @test [homotopy_group(r3, k) for k in 2:4] == [homotopy_group(plain, k) for k in 2:4] && all(d -> d.coefficients === :BigInt, r3.degrees)
        # every width fails: the degree is :overflow, the later ones are not computed, and the earlier ones are kept
        ro = Base.ScopedValues.with(() -> homotopy_groups(sphere(3), 4; verbose = false), INJECT_OVERFLOW => (Int, Int128, BigInt))
        @test ro.degrees[1].status === :overflow && occursin("overflow", ro.degrees[1].reason) && all(d -> d.status === :not_computed, ro.degrees[2:end])
        @test occursin("overflow", sprint(show, MIME"text/plain"(), ro))
        @test JSON3.read(JSON3.write(homotopy_dict(ro)))[:degrees][Symbol("2")][:status] == "overflow"
    end

    @testset "E^r: the lattices widen too" begin
        k = 3
        C = complex_from_matrices([1, 1, 1, 0, 0, 0, 0], [zeros(Int, 1, 1), reshape([k], 1, 1), zeros(Int, 1, 0), zeros(Int, 0, 0), zeros(Int, 0, 0), zeros(Int, 0, 0)])
        mk() = filtered_complex(C, (n, i) -> n == 2 ? 3 : 0)
        g0 = spectral_sequence_group(mk(), 1, 3, -1)
        w = Threads.Atomic{Int}(1)
        g1 = Base.ScopedValues.with(() -> spectral_sequence_group(mk(), 1, 3, -1), ACTIVE_WIDTH => w, INJECT_OVERFLOW => (Int,))
        @test g1 == g0 && w[] == 2
    end
end
