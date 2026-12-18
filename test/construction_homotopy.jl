# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: two constructions of one homotopy type agree on homology and homotopy groups: M(Z/p, 1) by disk-pasting and as a cofiber, Sigma RP^2
# and M(Z/2, 2). Continued in test/construction_products_and_suspensions.jl; homology checks in test/construction_checks.jl.
@isdefined(stunted_cellular) || include(joinpath(@__DIR__, "construction_helpers.jl"))

@time @testset "two constructions of one homotopy type" begin
    # M(Z/p, 1): disk-pasting and the cofiber of the degree-p map; then their suspensions through the tower
    for p in (2, 3, 5)
        C = cofiber(degree_on(p, p))
        @test space_homology(C, 3) == space_homology(Space(moore_space(p, 1)), 3)
        @test pig(suspension(C), 4) == pig(suspension(Space(moore_space(p, 1))), 4)
    end
    # Sigma RP^2 and M(Z/2, 2)
    @test space_homology(suspension(real_projective_space(2)), 4) == space_homology(Space(moore_space(2, 2)), 4)
    @test pig(suspension(real_projective_space(2)), 4) == pig(moore_space(2, 2), 4) == [Zmc(2), Zmc(4), Zmc(4)]
end
