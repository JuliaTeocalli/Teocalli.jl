# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests, continued from test/construction_homotopy.jl (split for the time of a group): Sigma S^n against S^(n+1); the reduction identities of
# the equivalences the constructions carry; the direct and the structural route of a finite product.
@isdefined(stunted_cellular) || include(joinpath(@__DIR__, "construction_helpers.jl"))

@time @testset "two constructions of one homotopy type, continued" begin
    # Sigma S^n and S^(n+1)
    for (n, k) in ((1, 4), (2, 5))                                  # larger n are too slow for the fast suite
        @test pig(suspension(Space(sphere(n))), k) == pig(sphere(n + 1), k)
    end
    # the equivalences these constructions carry: fg = 1, gf + dh + hd = 1, fh = hg = hh = 0 on both reductions
    @test isempty(equivalence_failures(effective_homology(quotient(skeleton_inclusion(real_projective_space(5), 2); route = :cofiber)), 0:5))
    @test isempty(equivalence_failures(effective_homology(suspension(stunted_projective_space(4, 1))), 0:5))
    @test isempty(equivalence_failures(effective_homology(complex_projective_space(2)), 0:4))
    # a finite construction: the direct and the structural route
    @test pig(Space(sphere(2)) × sphere(2), 3) == pig(Space(sphere(2)) × sphere(2), 3; effective = :structural) == [AbelianGroup(2, Int[]), AbelianGroup(2, Int[])]
end
