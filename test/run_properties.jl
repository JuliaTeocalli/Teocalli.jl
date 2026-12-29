# SPDX-License-Identifier: GPL-3.0-or-later
# The property tests with generated examples (weekly in CI, and on demand): julia --project=test -t 2 test/run_properties.jl
# TEOCALLI_PROPERTY_EXAMPLES sets the number of examples per property (default 200; the tower properties run a tenth of it, the batch properties draw TEOCALLI_BATCH_DRAWS inputs),
# TEOCALLI_PROPERTY_SEED the seed of the generator (default: a fresh one, printed, so that a run can be repeated). A failure is shrunk, and the log prints the counterexample; Supposition also
# records it in test/SuppositionDB/ (git-ignored), which replays it on later local runs. Once its cause is fixed, add the counterexample as an explicit @test beside its property,
# so that the fast suite checks it on every run (see CONTRIBUTING.md). TEOCALLI_PROPERTY_SUITES (comma separated; default all) selects
# among algebra, spaces, tower, batch.
using Random
const PROPERTY_EXAMPLES = parse(Int, get(ENV, "TEOCALLI_PROPERTY_EXAMPLES", "200"))
const PROPERTY_SEED = haskey(ENV, "TEOCALLI_PROPERTY_SEED") ? parse(UInt64, ENV["TEOCALLI_PROPERTY_SEED"]) : rand(RandomDevice(), UInt64)
const SUITES = split(get(ENV, "TEOCALLI_PROPERTY_SUITES", "algebra,spaces,tower,batch"), ",")
println("property tests: $(PROPERTY_EXAMPLES) examples each, TEOCALLI_PROPERTY_SEED=$(PROPERTY_SEED), suites $(join(SUITES, ", "))")
"algebra" in SUITES && include(joinpath(@__DIR__, "properties.jl"))
"spaces" in SUITES && include(joinpath(@__DIR__, "properties_spaces.jl"))
"tower" in SUITES && include(joinpath(@__DIR__, "properties_tower.jl"))
if "batch" in SUITES
    ENV["TEOCALLI_BATCH_SEED"] = string(PROPERTY_SEED)
    ENV["TEOCALLI_BATCH_DRAWS"] = get(ENV, "TEOCALLI_BATCH_DRAWS", string(max(4, PROPERTY_EXAMPLES ÷ 50)))
    include(joinpath(@__DIR__, "batch", "properties.jl"))
    include(joinpath(@__DIR__, "batch", "properties_resume.jl"))
end
