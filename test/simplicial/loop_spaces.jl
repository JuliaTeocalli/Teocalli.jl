# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: Kan's loop group of a simplicial set.
using Test
using Random
using Teocalli
using Teocalli: AbstractSimplex, Loop, LoopPower, normalize_loop, unnormalize_loop, degeneracy_div, remove_bit, degeneracy_compose, null_loop, loop_space, sphere, sphere_wedge, moore, cartesian_product, face,
    group_law_failures, simplicial_set_failures, a_group_multiplication4, a_grin4, mask, simplicial_group_failures, apowr_niloop

@testset "loop spaces" begin
    @testset "degeneracy_div inverts degeneracy_compose" begin
        for d in (0, 1, 2, 5, 6, 9), e in (0, 1, 2, 3, 5, 10)
            @test degeneracy_div(degeneracy_compose(d, e), d) == e
        end
        @test remove_bit(0b1011, 1) == 0b101
    end

    # a few loops of dimension m in the loop group of X: words of at most `len` letters, each a power of an abstract simplex of dimension m + 1 without the last degeneracy
    function sample_loops(X, m, len; rng = Xoshiro(3))
        G = typeof(X).parameters[1]
        letters = LoopPower{G}[]
        for n in 0:m + 1, g in X.basis(n)
            n == 0 && continue
            k = m + 1 - n
            for degeneracy in 0:(1 << (m + 1)) - 1
                (count_ones(degeneracy) == k && (degeneracy >> m) & 1 == 0) || continue
                for e in (1, -1, 2)
                    push!(letters, LoopPower{G}(degeneracy, g, e))
                end
            end
        end
        out = AbstractSimplex{Loop{G}}[]
        for _ in 1:(isempty(letters) ? 0 : 40)
            w = LoopPower{G}[]                                                  # a reduced word: adjacent powers of one simplex merged
            for _ in 1:rand(rng, 0:len)
                w = apowr_niloop(letters[rand(rng, 1:length(letters))], w)
            end
            push!(out, normalize_loop(m, reverse(w)))
        end
        push!(out, normalize_loop(m, LoopPower{G}[]))
        return unique(out)
    end

    @testset "group laws and simplicial identities on $nm" for (nm, X, top) in [("S^2", sphere(2), 3), ("S^3", sphere(3), 3), ("S^2 v S^2", sphere_wedge(2, 2), 3), ("M(Z/2,2)", moore(2, 2), 3)]
        Gx = loop_space(X)
        for m in 1:top
            sl = sample_loops(X, m, 3)
            @test isempty(group_law_failures(Gx, m, sl; abelian = false))
        end
        # the simplicial identities d_i d_j = d_{j-1} d_i on nondegenerate loops
        sample = n -> [a.geometric_simplex for a in sample_loops(X, n, 3) if a.degeneracy == 0 && !isempty(a.geometric_simplex.list)]
        @test isempty(simplicial_set_failures(Gx.set, top; sample = sample))
    end

    @testset "the loop group of the 2-sphere" begin
        X = sphere(2); Gx = loop_space(X)
        e = Gx.set.base_point
        @test e == null_loop(Int32)
        x = Loop{Int32}([LoopPower{Int32}(0, Int32(1), 1)])           # the 2-simplex of S^2 as a 1-simplex of GS^2
        @test face(Gx.set, 0, AbstractSimplex{Loop{Int32}}(0, x), 1) == AbstractSimplex{Loop{Int32}}(mask(0), e)
        @test face(Gx.set, 1, AbstractSimplex{Loop{Int32}}(0, x), 1) == AbstractSimplex{Loop{Int32}}(mask(0), e)
        # x x^-1 = e
        @test a_group_multiplication4(Gx, 1, AbstractSimplex{Loop{Int32}}(0, x), a_grin4(Gx, 1, AbstractSimplex{Loop{Int32}}(0, x))) == AbstractSimplex{Loop{Int32}}(mask(1), e)
    end

    @testset "iterated loop spaces and a refusal" begin
        X = sphere(3)
        G2 = loop_space(X, 2)
        @test G2.set.base_point isa Loop
        @test isempty(group_law_failures(G2, 1, [AbstractSimplex{typeof(G2.set.base_point)}(mask(1), G2.set.base_point)]; abelian = false))
        @test_throws ArgumentError loop_space(Teocalli.input_model([[1, 2], [2, 3], [1, 3], [4, 5], [5, 6], [4, 6]], :raw))
    end
end
