# SPDX-License-Identifier: GPL-3.0-or-later
# Property-based tests (Supposition.jl, modelled on Hypothesis): the seeded generators of algebra/helpers.jl driven by generated parameters, so that every run draws
# fresh examples and a failure is shrunk to a small counterexample, and a stateful test of the memo tables. The includer defines `PROPERTY_EXAMPLES` (the number of
# generated examples per property) and `PROPERTY_SEED` (of the generator's RNG): run_properties.jl (weekly: many examples, a fresh seed) or property_replay.jl (in the
# fast suite: one example from a fixed seed, so that the definitions are exercised, plus any counterexamples recorded locally in SuppositionDB/). A failing property records its shrunk counterexample in SuppositionDB/ (git-ignored); one worth keeping is added as an explicit @test beside its property.
using Test
using Random
using Supposition, Supposition.Data
using Teocalli
using Teocalli: AbelianGroup, complex_from_matrices, homology_group, reduction_failures, check_dd, dmatrix, generator_count, elimination_reduction, basic_perturbation,
    product_complexes, eilenberg_zilber, sphere, moore, delta, differential_of_generator, diff_compute, apply_to_generator, shed_memos!, compact_memos!, clear_memo!
include(joinpath(@__DIR__, "algebra", "helpers.jl"))

const PROPERTY_DB = isdefined(Main, :PROPERTY_DB) ? Main.PROPERTY_DB : Supposition.DirectoryDB(joinpath(@__DIR__, "SuppositionDB"))

# The generators (shapes of the algebra layer, spaces) are in generators.jl.
isdefined(Main, :GENERATORS_LOADED) || include(joinpath(@__DIR__, "generators.jl"))

# ---- properties -----------------------------------------------------------------------------------------------------------------------------------------------

@testset "properties ($(PROPERTY_EXAMPLES) generated examples each, seed $(PROPERTY_SEED))" begin
    # homology of a random complex with a known answer, by both methods (elimination then Smith form, and the Smith form alone)
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function homology_of_random_complexes(s = COMPLEX_SHAPE)
        dims, mats, expected = random_complex_data(Xoshiro(s.seed), s.xs, s.ys, s.diags; nops = s.nops, maxop = s.maxop)
        C = complex_from_matrices(dims, mats)
        all(n -> homology_group(C, n) == expected[n + 1] && homology_group(C, n; eliminate = false) == expected[n + 1], 0:s.top)
    end

    # a random reduction onto a random complex: the seven identities, and the top has the bottom's homology
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function reductions_onto_random_complexes(s = COMPLEX_SHAPE, maxpairs = Data.Integers(0, 3), rseed = SEEDS)
        dims, mats, expected = random_complex_data(Xoshiro(s.seed), s.xs, s.ys, s.diags; nops = s.nops, maxop = s.maxop)
        C = complex_from_matrices(dims, mats)
        ρ = random_reduction_onto(Xoshiro(rseed), C, s.top; maxpairs, nops = s.nops)
        isempty(reduction_failures(ρ, 0:s.top)) && check_dd(ρ.top_complex, s.top) && all(n -> homology_group(ρ.top_complex, n) == expected[n + 1], 0:s.top)
    end

    # the basic perturbation lemma on a random filtered complex and a filtration-lowering perturbation: the perturbed reduction is a reduction
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function basic_perturbation_lemma(p = LEVELED_SHAPE)
        rng = Xoshiro(p.seed)
        dims, mats, levels = random_leveled_complex(rng, p.nlev, p.top)
        C = complex_from_matrices(dims, mats; name = "lev")
        ρ = elimination_reduction(C, p.top)
        dels = random_lowering_perturbation(rng, mats, levels, p.nlev; density = p.density)
        δ = matrix_morphism(C, C, -1, Dict(n => dels[n] for n in 1:p.top); name = "δ")
        ρ2, _ = basic_perturbation(ρ, δ; maxiter = p.nlev - 1)
        isempty(reduction_failures(ρ2, 0:p.top)) && check_dd(ρ2.top_complex, p.top) && check_dd(ρ2.bottom_complex, p.top) &&
            all(n -> Matrix(dmatrix(ρ2.top_complex, n)) == mats[n] + dels[n], 1:p.top)
    end

    # the Eilenberg-Zilber reduction of a product of two small simplicial sets (AW EML = 1 among its identities), in every degree
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function eilenberg_zilber_identities(pair = SMALL_PAIR)
        (_, mkx, dx), (_, mky, dy) = set_named(pair[1]), set_named(pair[2])
        pc = product_complexes(mkx(), mky())
        top = dx + dy
        check_dd(pc.CP, top + 1) && isempty(reduction_failures(eilenberg_zilber(pc), 0:top + 1))
    end

    # stateful: any interleaving of evaluations, shedding, repacking and clearing of the memo tables returns the values computed without a memo
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function memo_values_survive_shedding(pair = SMALL_PAIR, ops = Data.Vectors(Data.Integers(0, 10_000); max_size = 60))
        (_, mkx, dx), (_, mky, dy) = set_named(pair[1]), set_named(pair[2])
        pc = product_complexes(mkx(), mky())
        ρ = eilenberg_zilber(pc)
        top = dx + dy
        maps = (ρ.g, ρ.h)                                     # EML and the homotopy: memoised morphisms of the product
        old = Teocalli.MEMO_SHED_MIN[]; Teocalli.MEMO_SHED_MIN[] = 0
        ok = true
        try
            for v in ops
                kind = v % 5; n = (v ÷ 5) % (top + 1); r = v ÷ 50
                if kind == 0                                  # the differential of the product: memoised against computed
                    k = generator_count(pc.CP, n); k == 0 && continue
                    id = r % k + 1
                    ok &= differential_of_generator(pc.CP, n, id) == diff_compute(pc.CP, n, id)
                elseif kind == 1                              # a morphism: memoised against its definition
                    m = maps[r % 2 + 1]
                    k = generator_count(m.source, n); k == 0 && continue
                    id = (r ÷ 2) % k + 1
                    ok &= apply_to_generator(m, n, id) == m.rule(n, Int32(id))
                elseif kind == 2
                    shed_memos!(typemax(Int))
                elseif kind == 3
                    compact_memos!(typemax(Int))
                else
                    clear_memo!(r % 2 == 0 ? pc.CP.memo : maps[r % 4 ÷ 2 + 1].memo)
                end
                ok || break
            end
        finally
            Teocalli.MEMO_SHED_MIN[] = old
        end
        ok
    end
end
