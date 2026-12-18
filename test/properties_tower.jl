# SPDX-License-Identifier: GPL-3.0-or-later
# Property tests of the Whitehead tower driver: over random simply connected complexes (generators.jl, `SC_FACETS`), the homotopy groups and the canonical
# result do not depend on how the computation is run. The includer defines `PROPERTY_EXAMPLES` and `PROPERTY_SEED` (see properties.jl); a tower costs far more than the
# other properties, so each runs `max(1, PROPERTY_EXAMPLES ÷ HEAVY)` examples (`HEAVY` = 10).
#   labels, model, route          the groups of the relabelled complex, of the :reduce and :contractible models, of both routes, of one barycentric subdivision
#   execution                     the same canonical bytes (`canonical_json(to_dict(r))`) with one worker and with several, with memo shedding forced at every check
#                                 point, with the shedding off, with other settings of the ExecutionConfig
#   elimination                   the homology of the stages with and without the elimination step of `homology_group`
#   interruption                  a run cancelled after a degree: the degrees it finished are the uninterrupted run's, and a rerun gives the uninterrupted bytes
# The batch properties (Batch runs equal direct calls) are in batch/properties.jl.
using Test
using Random
using Supposition, Supposition.Data
using Teocalli
using Teocalli: AbelianGroup, homotopy_groups, homotopy_group, canonical_json, to_dict, ExecutionConfig, ResourceBudget, with_fields, request_cancel!, cancel_requested, clear_cancel!,
    budget_sheds, PARALLEL_MIN, PARALLEL_WORKERS, MEMO_SHED_MIN, BYPASS, input_model, whitehead_base, kill_degree, homology, homology_group, stage_homology, top_dimension, GiB
isdefined(Main, :GENERATORS_LOADED) || include(joinpath(@__DIR__, "generators.jl"))

const PROPERTY_DB = isdefined(Main, :PROPERTY_DB) ? Main.PROPERTY_DB : Supposition.DirectoryDB(joinpath(@__DIR__, "SuppositionDB"))
const HEAVY = 10
heavy_examples() = max(1, PROPERTY_EXAMPLES ÷ HEAVY)

tower(fs, n; kw...) = homotopy_groups(fs, n; verbose = false, kw...)
groups(r) = [homotopy_group(r, k) for k in 2:r.n]
all_computed(r) = all(d -> d.status === :computed, r.degrees)
bytes(r) = canonical_json(to_dict(r))

"Run `f` with a parallel region for every differential matrix with a column (the default is 64 columns) on up to `workers` workers, and with `MEMO_SHED_MIN` = `shed_min` if given (0: every memo table can be shed); restores the settings."
function with_settings(f; workers = 4, shed_min = nothing)
    old = (PARALLEL_MIN[], PARALLEL_WORKERS[], MEMO_SHED_MIN[])
    PARALLEL_MIN[] = 1; PARALLEL_WORKERS[] = workers
    shed_min === nothing || (MEMO_SHED_MIN[] = shed_min)
    try
        return f()
    finally
        PARALLEL_MIN[], PARALLEL_WORKERS[], MEMO_SHED_MIN[] = old
    end
end

# The two switches the properties rely on really act: with the settings above the memo tables are shed during a small tower, and with several threads parallel regions run.
@testset "the settings of the tower properties take effect" begin
    sheds = Ref(0)
    r = with_settings(; workers = 1, shed_min = 0) do
        tower(NAMED_SC[2], 4; budget = ResourceBudget(soft = 1_000_000), on_degree = _ -> sheds[] = max(sheds[], budget_sheds()[1]))
    end
    @test all_computed(r) && sheds[] > 0
    if Threads.nthreads() > 1
        regions0 = Teocalli.PARALLEL_REGIONS[]
        r = with_settings(() -> tower(NAMED_SC[1], 4; exec = ExecutionConfig(workers = 4)); workers = 4)
        @test all_computed(r) && Teocalli.PARALLEL_REGIONS[] > regions0 + 5
    end
end

@testset "tower properties ($(heavy_examples()) generated examples each, seed $(PROPERTY_SEED))" begin
    # the labels of the vertices, the model and the route, and one barycentric subdivision of a small complex, do not change the groups
    @check max_examples = heavy_examples() db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function tower_groups_independent_of_labels_model_route(fs = SC_FACETS, seed = RELABEL)
        ref = tower(fs, 3)
        ok = all_computed(ref)
        ok &= groups(tower(relabel(fs, seed), 3)) == groups(ref)
        ok &= groups(tower(fs, 3; model = :reduce)) == groups(ref)
        ok &= groups(tower(fs, 3; route = :summand)) == groups(ref)
        sum(factorial(length(f)) for f in fs) <= 30 && (ok &= groups(tower(barycentric(fs), 3)) == groups(ref))
        ok
    end

    # the same bytes: with one worker and several (parallel regions forced), with the memo tables shed at every check point, with shedding off, with other execution settings
    @check max_examples = heavy_examples() db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function tower_bytes_independent_of_execution(fs = SC_FACETS)
        ref = bytes(tower(fs, 3; exec = ExecutionConfig(workers = 1)))
        ok = true
        ok &= with_settings(() -> bytes(tower(fs, 3; exec = ExecutionConfig(workers = 4)))) == ref
        sheds = Ref(0)
        shed = with_settings(; workers = 1, shed_min = 0) do
            bytes(tower(fs, 3; budget = ResourceBudget(soft = 1_000_000), on_degree = _ -> sheds[] = max(sheds[], budget_sheds()[1])))
        end
        ok &= shed == ref
        ok &= bytes(tower(fs, 3; exec = ExecutionConfig(workers = 1, memo_shedding = :off))) == ref
        ok &= bytes(tower(fs, 3; exec = ExecutionConfig(workers = 2, memory = 6GiB, memo_shedding = :near_limit))) == ref
        ok &= bytes(tower(fs, 3; exec = ExecutionConfig(workers = 1), identities = :off, tower_homology = :tower)) == ref
        ok
    end

    # the homology of the stages does not depend on the elimination step: the base stage, and the stage after the kill of pi_2
    @check max_examples = heavy_examples() db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function stage_homology_independent_of_elimination(fs = SC_FACETS)
        X = input_model(fs, :contractible)
        top = top_dimension(X)
        S = whitehead_base(X; top)
        ok = true
        for i in 1:min(top, 3)
            ok &= homology_group(S.effective_equivalence.right_complex, i; eliminate = false) == stage_homology(S, i)
        end
        H = homology(S.effective_equivalence.right_complex, 2)
        if !(H.group.free_rank == 0 && isempty(H.group.torsion))
            S2 = kill_degree(S, 2; H)
            for i in 1:min(top, 3)
                ok &= homology_group(S2.effective_equivalence.right_complex, i; eliminate = false) == stage_homology(S2, i)
            end
        end
        ok
    end

    # a run cancelled after a degree: what it finished is the uninterrupted run's, the rest is interrupted, the flag is cleared; a rerun gives the uninterrupted bytes
    @check max_examples = heavy_examples() db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function interrupted_then_rerun_equals_uninterrupted(fs = SC_FACETS, cut = Data.Integers(2, 3))
        ref = tower(fs, 4)
        cancelled = tower(fs, 4; on_degree = d -> d.k == cut && request_cancel!())
        ok = !cancel_requested()
        ok &= [d.status for d in cancelled.degrees] == [k <= cut ? :computed : :interrupted for k in 2:4]
        ok &= groups(cancelled)[1:cut - 1] == groups(ref)[1:cut - 1]
        ok & (bytes(tower(fs, 4)) == bytes(ref))
    end
end
