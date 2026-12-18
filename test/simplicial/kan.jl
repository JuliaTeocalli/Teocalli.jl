# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Kan fillers of the loop groups and of a hand-built group.
using Test
using Random
using Teocalli
using Teocalli: AbstractSimplex, Loop, LoopPower, loop_space, sphere, sphere_wedge, moore, simplicial_group_kan_fill, check_kan, check_hat, face, normalize_loop, apowr_niloop, mask, degenerate1

@testset "kan fillers" begin
    @testset "horns of the loop group of $nm" for (nm, X) in [("S^2", sphere(2)), ("S^3", sphere(3)), ("S^2 v S^2", sphere_wedge(2, 2)), ("M(Z/2,2)", moore(2, 2))]
        Gx = loop_space(X); kan_fill = simplicial_group_kan_fill(Gx)
        G = typeof(X).parameters[1]
        rng = Xoshiro(17)
        nfilled = 0
        for dimension in 1:3
            # simplices of dimension dimension: words of letters of dimension dimension + 1 (no last degeneracy), the faces of one of them are a horn for every index
            letters = LoopPower{G}[]
            for n in 1:dimension + 1, g in X.basis(n), degeneracy in 0:(1 << (dimension + 1)) - 1
                (count_ones(degeneracy) == dimension + 1 - n && (degeneracy >> dimension) & 1 == 0) || continue
                for e in (1, -1); push!(letters, LoopPower{G}(degeneracy, g, e)); end
            end
            isempty(letters) && continue
            for _ in 1:25
                w = LoopPower{G}[]
                for _ in 1:rand(rng, 1:3); w = apowr_niloop(letters[rand(rng, 1:length(letters))], w); end
                y = normalize_loop(dimension, reverse(w))
                for indx in 0:dimension
                    hat = AbstractSimplex{Loop{G}}[face(Gx.set, j, y, dimension) for j in 0:dimension if j != indx]
                    @test isempty(check_kan(Gx, kan_fill, indx, dimension, hat))
                    nfilled += 1
                end
            end
        end
        @test nfilled > 0
    end
    @testset "refusals" begin
        Gx = loop_space(sphere(2))
        kan_fill = simplicial_group_kan_fill(Gx)
        @test_throws ArgumentError kan_fill(0, 2, AbstractSimplex{Loop{Int32}}[])
    end
end
