# SPDX-License-Identifier: GPL-3.0-or-later
# The tower properties in the fast suite: one example per property from a fixed seed, plus any counterexamples recorded locally in SuppositionDB/ (see property_replay.jl).
const PROPERTY_EXAMPLES = 1
const PROPERTY_SEED = 0x0000_2026
include(joinpath(@__DIR__, "properties_tower.jl"))
