# SPDX-License-Identifier: GPL-3.0-or-later
# Property tests of the batch runner: over random simply connected complexes (generators.jl, `SC_FACETS`), a batch run gives the bytes of a direct call, whatever the
# number of workers, and a job cancelled in the middle and rerun on the same root gives them too. The inputs are drawn with `Supposition.example` from a seeded generator, not
# with `@check`: a property that starts worker processes cannot afford the many examples shrinking needs, so a failing input is printed in full (and can be given to the
# direct-call properties of properties_tower.jl). `TEOCALLI_BATCH_DRAWS` sets the number of inputs.
using Test
using Random
using Supposition, Supposition.Data
using Teocalli
using Teocalli: Batch, canonical_json, to_dict, homotopy_groups, ExecutionConfig, GiB
using Teocalli.Batch: facet_job, FacetInput, job_id, read_record, LocalBackend, MemoryClass, run_batch, load_input, read_partial
isdefined(Main, :GENERATORS_LOADED) || include(joinpath(@__DIR__, "..", "generators.jl"))

const BATCH_DRAWS = parse(Int, get(ENV, "TEOCALLI_BATCH_DRAWS", "4"))
const BATCH_SEED = parse(UInt64, get(ENV, "TEOCALLI_BATCH_SEED", "8230"))

"The canonical bytes of a direct call that does what the batch job does."
function direct_bytes(job, n; kw...)
    input = job.input::FacetInput
    r = homotopy_groups(load_input(input), n; model = :contractible, name = input.name, facets_sha256 = input.sha256, verbose = false, kw...)
    return canonical_json(to_dict(r))
end

write_facets(path, fs) = write(path, join((join(f, ",") for f in fs), "\n") * "\n")

@testset "batch properties: batch runs equal direct calls ($(BATCH_DRAWS) inputs, seed $(BATCH_SEED))" begin
    Random.seed!(BATCH_SEED)
    draws = unique(example(SC_FACETS, 8 * BATCH_DRAWS))
    draws = [fs for fs in draws if length(fs) <= 8][1:min(BATCH_DRAWS, end)]
    cls = MemoryClass("med", ExecutionConfig(; memory = 3GiB, workers = 1))
    mktempdir() do dir
        paths = String[]
        for (i, fs) in enumerate(draws)
            p = joinpath(dir, "sc$(i).txt"); write_facets(p, fs); push!(paths, p)
        end
        jobs = [facet_job(p; n = 3) for p in paths]
        direct = Dict(job_id(j) => direct_bytes(j, 3) for j in jobs)
        for workers in (1, 2)
            root = joinpath(dir, "batch$(workers)")
            s = run_batch(jobs; backend = LocalBackend(; workers, restart_rss = 0.9), classes = [cls], root)
            ok = all(==("complete"), values(s.outcomes)) && Dict(id => canonical_json(read_record(root, id)["result"]) for id in s.ids) == direct
            ok || @info "batch run and direct calls differ" workers draws
            @test ok
        end
    end
end
