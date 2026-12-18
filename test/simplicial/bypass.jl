# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the bypass of the bottom perturbation on generators below the twisting degree gives exactly the differential of the generic path:
# for several stages, every generator of the effective bottom complex in the low degrees has the same boundary with the bypass on and off, and the bypass does
# the work with fewer evaluations.
using Test
using Teocalli
using Teocalli: sphere, whitehead_base, kill_degree, generator_count, differential_of_generator, cartesian_product, input_model, terms, EVAL_STATS, WATCH_ENABLED

bottom_differentials(S, N) = [[Tuple(terms(differential_of_generator(S.effective_equivalence.right_complex, d, id))) for id in 1:generator_count(S.effective_equivalence.right_complex, d)] for d in 1:N]

function stage_pair(base, steps, N)
    out = Vector{Any}[]
    for on in (true, false)
        Teocalli.BYPASS[] = on
        S = base()
        diffs = Any[]
        for (n, N_) in steps
            S = kill_degree(S, n)
            push!(diffs, bottom_differentials(S, N_))
        end
        push!(out, diffs)
    end
    Teocalli.BYPASS[] = true
    return out
end

@testset "bypass of the bottom perturbation below the twisting degree" begin
    @testset "S^2 x S^2: kill of pi_2 = Z^2 (fibre K(Z,1)^2), degrees 1..4" begin
        mk() = whitehead_base(cartesian_product(sphere(2), sphere(2)); top = 4)
        on, off = stage_pair(mk, [(2, 4)], 4)
        @test on == off
    end
    @testset "S^3: stages 2 and 3 (fibres K(Z,2), K(Z/2,3)), degrees 1..5" begin
        mk() = whitehead_base(sphere(3))
        on, off = stage_pair(mk, [(3, 5), (4, 5)], 5)
        @test on == off
    end
    @testset "S^2: stages 2 and 3 (fibres K(Z,1), K(Z,2)), degrees 1..4" begin
        mk() = whitehead_base(sphere(2))
        on, off = stage_pair(mk, [(2, 4), (3, 4)], 4)
        @test on == off
    end
    @testset "the bypass evaluates less" begin
        mk() = whitehead_base(cartesian_product(sphere(2), sphere(2)); top = 4)
        count_evals(on) = begin
            Teocalli.BYPASS[] = on; WATCH_ENABLED[] = true; empty!(EVAL_STATS)
            S = kill_degree(mk(), 2)
            bottom_differentials(S, 4)
            n = sum(s.evals for s in values(EVAL_STATS); init = 0)
            WATCH_ENABLED[] = false; Teocalli.BYPASS[] = true
            n
        end
        @test count_evals(true) < count_evals(false)
    end
end
