# SPDX-License-Identifier: GPL-3.0-or-later
# The property tests in the fast suite: the counterexamples recorded in SuppositionDB/ (by a failing nightly run) are replayed, and one example per property is drawn
# from a fixed seed, so that the definitions are exercised; no other example is generated. The tower properties are in property_replay_tower.jl (a group of their own).
const PROPERTY_EXAMPLES = 1
const PROPERTY_SEED = 0x0000_2026
include(joinpath(@__DIR__, "properties.jl"))
include(joinpath(@__DIR__, "properties_spaces.jl"))
