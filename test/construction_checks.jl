# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: theorem checks on the constructions (suspension, wedge, cofiber, pushout, stunted projective spaces). The ranks over a field are
# computed here by dense elimination on the matrices of the chain complexes and chain maps (no code of src/ for the linear algebra); the stunted
# projective spaces against the cellular complex written here. Two constructions of one homotopy type: test/construction_homotopy.jl.
@isdefined(stunted_cellular) || include(joinpath(@__DIR__, "construction_helpers.jl"))

@time @testset "construction checks" begin
    @testset "suspension: homology shifts, Freudenthal" begin
        for X in (real_projective_space(4), stunted_projective_space(5, 2), complex_projective_space(2), sphere(2) ∨ sphere(3), Space(moore_space(3, 2)))
            top = top_dimension(X.set)
            H, SH = space_homology(X, top + 1), space_homology(suspension(X), top + 2)
            @test SH[2] == Oc && all(SH[q + 2] == H[q + 1] for q in 1:top + 1)     # H~_(q+1)(Sigma X) = H~_q(X), q >= 1, and H_1(Sigma X) = 0
            @test space_homology(suspension(X), top + 2; route = :effective_homology) == SH
        end
        # pi_(k+1)(Sigma X) = pi_k(X) for k <= 2c, X c-connected: S^2 and M(Z/3, 2) (c = 1, k = 2), RP^5/RP^2 (c = 2, k = 3)
        @test pig(suspension(Space(sphere(2))), 3)[2] == pig(sphere(2), 2)[1] == Zc
        @test pig(suspension(Space(moore_space(3, 2))), 3)[2] == pig(moore_space(3, 2), 2)[1] == Zmc(3)
        @test pig(suspension(stunted_projective_space(5, 2)), 4)[3] == pig(stunted_projective_space(5, 2), 3)[2] == Zmc(2)
    end

    @testset "wedge: homology is additive, Hilton-Milnor" begin
        for (X, Y) in ((complex_projective_space(2), Space(sphere(3))), (real_projective_space(4), Space(moore_space(3, 2))), (stunted_projective_space(5, 2), Space(sphere(2))))
            t = max(top_dimension(X.set), top_dimension(Y.set)) + 1
            HX, HY, HW = space_homology(X, t), space_homology(Y, t), space_homology(X ∨ Y, t)
            @test HW[1] == Zc && all(HW[q + 1] == Teocalli.direct_sum([HX[q + 1], HY[q + 1]]) for q in 1:t)
            @test space_homology(X ∨ Y, t; route = :effective_homology) == HW
        end
        # Hilton-Milnor: pi_2(S^2 v S^3) = Z, pi_3 = pi_3(S^2) + pi_3(S^3) = Z^2; the wedge of the constructions and sphere_wedge agree
        W = sphere(2) ∨ sphere(3)
        @test pig(W, 3) == pig(sphere_wedge(2, 3), 3) == [Zc, AbelianGroup(2, Int[])]
        @test pig(W, 3; effective = :structural) == pig(W, 3)
    end

    @testset "cofiber: the long exact sequence on ranks, Euler characteristic" begin
        maps = Any[degree_on(4, 2), degree_on(5, 3), degree_on(3, 0), skeleton_inclusion(real_projective_space(5), 2), skeleton_inclusion(real_projective_space(6), 3), skeleton_inclusion(complex_projective_space(2), 2)]
        for m in maps
            Cf = cofiber(m)
            X, Y = m.source, m.target
            fm = simplicial_morphism_chain_map(m.f, X.chains, Y.chains)
            top = max(top_dimension(X.set) + 1, top_dimension(Y.set))
            for p in (0, 2, 3)
                for k in 1:top
                    coker = reduced_dim(Y.chains, k, p) - frank_star(fm, X.chains, Y.chains, k, p)
                    kerk1 = k == 1 ? 0 : reduced_dim(X.chains, k - 1, p) - frank_star(fm, X.chains, Y.chains, k - 1, p)      # X and Y are connected: H~_0 = 0
                    @test reduced_dim(Cf.chains, k, p) == coker + kerk1
                end
            end
            @test counts_euler(Cf) - 1 == (counts_euler(Y) - 1) - (counts_euler(X) - 1)
        end
    end

    @testset "pushouts: Mayer-Vietoris" begin
        # S^1 <-2- C6 -3-> S^1: H_1 = Z^2 / (2, 3) = Z, H_2 = 0 (the trefoil complement's homology)
        C6 = Space(pcircle_(6))
        f, g = degree_on(6, 2; source = C6), degree_on(6, 3; source = C6)                                          # the same source space
        P = pushout(f, g)
        @test space_homology(P, 3) == [Zc, Zc, Oc, Oc] == space_homology(P, 3; route = :effective_homology)
        X, Y, Z = f.source, f.target, g.target
        mf, mg = simplicial_morphism_chain_map(f.f, X.chains, Y.chains), simplicial_morphism_chain_map(g.f, X.chains, Z.chains)
        for p in (0, 2, 3), k in 1:2
            # rank of (f_*, g_*): H_k(X) -> H_k(Y) + H_k(Z), from the stacked matrices
            rk(k) = (Zx = fnullspace(dmat(X.chains, k), p); F = vcat(mmat(mf, X.chains, Y.chains, k) * Zx, mmat(mg, X.chains, Z.chains, k) * Zx);
                     B = cat(dmat(Y.chains, k + 1), dmat(Z.chains, k + 1); dims = (1, 2)); frank(hcat(F, B), p) - frank(B, p))
            coker = reduced_dim(Y.chains, k, p) + reduced_dim(Z.chains, k, p) - rk(k)
            kerk1 = k - 1 == 0 ? 0 : reduced_dim(X.chains, k - 1, p) - rk(k - 1)
            @test reduced_dim(P.chains, k, p) == coker + kerk1
        end
    end

    @testset "stunted projective spaces against the cellular complex" begin
        for n in 1:8, m in 0:n - 1
            expected = stunted_cellular(n, m, n + 1)
            @test space_homology(stunted_projective_space(n, m), n + 1) == expected
            m >= 1 && @test space_homology(quotient(skeleton_inclusion(real_projective_space(n), m)), n + 1) == expected
        end
        for (n, m) in ((4, 1), (5, 2), (6, 3))
            @test space_homology(quotient(skeleton_inclusion(real_projective_space(n), m); route = :cofiber), n + 1; route = :effective_homology) == stunted_cellular(n, m, n + 1)
        end
    end

end
