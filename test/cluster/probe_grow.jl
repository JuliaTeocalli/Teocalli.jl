# SPDX-License-Identifier: GPL-3.0-or-later
# Cluster-simulation tests, run in CI only (.github/workflows/cluster-sim.yml). Preloaded into every worker: the invariant `:_grow`, a job that keeps allocating live memory (64 MB steps)
# under the budget of its ExecutionConfig and checks the budget as the library's own loops do, so that it must stop with `over_budget(memory)` and never be killed by the container.
# Method: a probe job on the public budget API (`resource_budget`, `with_budget`, `check_budget`); ref: Teocalli.Budget.
using Teocalli
import Teocalli.Batch: register_invariant!, InvariantSpec
register_invariant!(:_grow, InvariantSpec(;
    kwargs = [:tag], run = function (input, kw, ctx)
        keep = Vector{Vector{UInt8}}()
        try
            Teocalli.with_budget(Teocalli.resource_budget(ctx.exec)) do
                while true
                    v = Vector{UInt8}(undef, 64_000_000); fill!(v, 0x01); push!(keep, v)
                    for _ in 1:256; Teocalli.check_budget("grow"); end            # the memory is read every 256th call
                end
            end
        catch e
            e isa Teocalli.OverBudget || rethrow()
            return (; outcome = string("over_budget(", e.limit, ")"), held = length(keep))
        end
    end,
    outcome = r -> r.outcome, to_dict = r -> Dict{String,Any}("held_mb" => r.held * 64)))
