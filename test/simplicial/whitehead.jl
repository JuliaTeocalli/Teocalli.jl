# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the Whitehead kill step: the path fibration of K(pi, n), the first stages of the tower of S^3, the reduction identities
# of every stage (sampled), the refusals.
using Test
using Teocalli
using Teocalli: AbelianGroup, sphere, whitehead_base, whitehead_stage, kill_summand, kill_degree, stage_homology, stage_identity_failures, k_z, k_z2, k_zp,
    fundamental_cocycle, fundamental_cocycles, kill_group, fibre_kspace, cartesian_product, homology, z_whitehead, z2_whitehead, zp_whitehead, input_model, cartesian_product, check_dd, generator_count, equivalence_failures

Zg(r) = AbelianGroup(r, Int[])
Tg(t...) = AbelianGroup(0, collect(Int, t))

@testset "Whitehead step" begin
    @testset "path fibration: killing H_n of K(pi, n) leaves a point" begin
        for (name, K) in (("K(Z,2)", k_z(2)), ("K(Z/2,2)", k_z2(2)), ("K(Z/3,2)", k_zp(3, 2)))
            S = whitehead_stage(K)
            T = kill_summand(S, 2)
            @test [stage_homology(T, k) for k in 0:4] == [Zg(1), Zg(0), Zg(0), Zg(0), Zg(0)]
            @test T.index == 2 && T.kill == (n = 2, moduli = [K.pi])
            @test isempty(stage_identity_failures(T, 3))
        end
    end

    @testset "S^3: the stages 2, 3, 4 of its tower" begin
        S1 = whitehead_base(sphere(3))
        @test [stage_homology(S1, k) for k in 0:4] == [Zg(1), Zg(0), Zg(0), Zg(1), Zg(0)]
        S2 = kill_degree(S1, 3)                                  # fibre K(Z,2): the 3-connected cover, H_4 = pi_4 = Z/2
        @test [stage_homology(S2, k) for k in 0:5] == [Zg(1), Zg(0), Zg(0), Zg(0), Tg(2), Zg(0)]
        S3 = kill_degree(S2, 4)                                  # fibre K(Z/2,3): H_5 = pi_5 = Z/2
        @test [stage_homology(S3, k) for k in 0:5] == [Zg(1), Zg(0), Zg(0), Zg(0), Zg(0), Tg(2)]
        for S in (S1, S2, S3)
            @test isempty(stage_identity_failures(S, 3))
        end
        # the stages know how they were made
        @test S3.kill == (n = 4, moduli = [2]) && S3.prev === S2 && S2.prev === S1 && S1.prev === nothing
        # a degree above the first nonzero one is refused (Hurewicz)
        @test_throws ArgumentError kill_degree(S1, 4)
    end

    @testset "reduced bases that are not 1-reduced" begin
        # the reduce model of S^3 has 6 nondegenerate 1-simplices: its tower is the contractible one (H_4 = pi_4 = Z/2, then H_5 = pi_5 = Z/2)
        R3 = input_model([Int32[j for j in 1:5 if j != i] for i in 1:5], :reduce)
        @test length(R3.basis(0)) == 1 && length(R3.basis(1)) == 6
        T1 = whitehead_base(R3)
        @test [stage_homology(T1, k) for k in 0:4] == [Zg(1), Zg(0), Zg(0), Zg(1), Zg(0)]
        T2 = kill_degree(T1, 3)
        @test [stage_homology(T2, k) for k in 0:5] == [Zg(1), Zg(0), Zg(0), Zg(0), Tg(2), Zg(0)]
        @test isempty(stage_identity_failures(T2, 3))
        # a product with a degree-1 part: the pulled-back class of H_2 of S^2(reduce) x S^2 is a cocycle on all of C_2, the stage kills it
        R2 = input_model([Int32[j for j in 1:4 if j != i] for i in 1:4], :reduce)
        @test length(R2.basis(1)) == 3
        B = cartesian_product(R2, sphere(2))
        U1 = whitehead_base(B; top = 4)
        @test [stage_homology(U1, k) for k in 0:3] == [Zg(1), Zg(0), Zg(2), Zg(0)]
        U2 = kill_summand(U1, 2)
        @test [stage_homology(U2, k) for k in 0:3] == [Zg(1), Zg(0), Zg(1), Zg(1)]
        @test isempty(stage_identity_failures(U2, 3))
        # refusals: two vertices, and H_1 != 0 (the circle, whose reduce model has one 1-simplex)
        @test_throws ArgumentError whitehead_base(input_model([[1, 2], [3, 4]], :raw))
        @test_throws ArgumentError whitehead_base(input_model([[1, 2], [2, 3], [1, 3]], :reduce))
    end

    @testset "the fibrations by modulus" begin
        S1 = whitehead_base(sphere(3))
        modulus, phi = fundamental_cocycle(S1, 3, 1)
        @test modulus == 0 && phi(Int32(1)) in (1, -1)
        fib, K = z_whitehead(S1.set, 3, phi)
        @test K.name == k_z(2).name && fib.fibre === K.group
        @test_throws ArgumentError zp_whitehead(2, S1.set, 3, phi)
        @test_throws ArgumentError z2_whitehead(S1.set, 1, phi)
    end

    @testset "the kill of a whole group" begin
        # S^2 x S^2: H_2 = Z^2; the one-stage kill with fibre K(Z,1)^2 and the two one-summand kills (two stages) give the same homology
        B = cartesian_product(sphere(2), sphere(2))
        S1 = whitehead_base(B; top = 4)
        H = homology(S1.effective_equivalence.right_complex, 2)
        phis = fundamental_cocycles(S1, H)
        @test length(phis) == 2 && H.moduli == [0, 0]
        for i in 1:2
            modulus, phi = fundamental_cocycle(S1, H, i)
            @test modulus == 0 && all(phi(g) == phis[i](g) for g in B.basis(2))
        end
        P = kill_degree(S1, 2)                                   # route = :product
        @test P.index == 2 && P.kill == (n = 2, moduli = [0, 0]) && P.prev === S1
        @test [stage_homology(P, k) for k in 0:3] == [Zg(1), Zg(0), Zg(0), Zg(2)]
        @test isempty(stage_identity_failures(P, 3))
        Q = kill_degree(S1, 2; route = :summand)
        @test Q.index == 3 && Q.kill == (n = 2, moduli = [0]) && Q.prev.kill == (n = 2, moduli = [0]) && Q.prev.prev === S1
        @test [stage_homology(Q, k) for k in 0:3] == [stage_homology(P, k) for k in 0:3]
        @test_throws ArgumentError kill_degree(S1, 2; route = :other)
        @test_throws ArgumentError kill_degree(S1, 3)            # Hurewicz
        @test kill_degree(P, 2) === P                           # nothing left to kill
        @test_throws ArgumentError kill_group(P, 2)
        # the path fibration of K(Z,2) x K(Z/3,2): the total space of the product fibration over itself is a point up to homology
        F = fibre_kspace([0, 3], 2)
        T = kill_group(whitehead_stage(F), 2)
        @test T.kill == (n = 2, moduli = [3, 0])
        @test [stage_homology(T, k) for k in 0:4] == [Zg(1), Zg(0), Zg(0), Zg(0), Zg(0)]
    end
end
