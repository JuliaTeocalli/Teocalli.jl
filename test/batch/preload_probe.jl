# SPDX-License-Identifier: GPL-3.0-or-later
# Included by the batch tests in the test process and, through `LocalBackend(preload = ...)`, in every worker: the invariant `:_probe`, whose behaviour the keywords choose.
#   parts = k      streams the parts "1".."k" (each `value = i^2`), sleeping `nap` seconds after each
#   mode = :ok     returns complete
#   mode = :crash  the process exits (status 3) after streaming part 2
#   mode = :bloat  allocates memory until the controller kills the worker
#   mode = :need  allocates `mb` megabytes, then completes (it is killed in a class too small for it)
#   mode = :hang   after its parts waits for a cancellation (a cancel file, or the end of the controller's pipe) and returns interrupted
#   mode = :fail   raises an error after streaming part 1
using Teocalli
import Teocalli.Batch: register_invariant!, InvariantSpec

register_invariant!(:_probe, InvariantSpec(;
    kwargs = [:parts, :nap, :mode, :tag, :mb], required = [:parts], symbols = [:mode],
    run = function (input, kw, ctx)
        mode = get(kw, :mode, :ok)
        for i in 1:kw.parts
            ctx.on_part(string(i), Dict{String,Any}("status" => "computed", "value" => i^2, "tag" => string(get(kw, :tag, ""))), Dict{String,Any}("cost" => Dict{String,Any}("peak_rss_bytes" => Int(Sys.maxrss())), "pid" => getpid()))
            sleep(get(kw, :nap, 0.0))
            if Teocalli.cancel_requested() && mode !== :hang                  # cooperative, as the budget's check points are
                Teocalli.clear_cancel!()
                return (; outcome = "interrupted", parts = kw.parts)
            end
            mode === :crash && i == 2 && exit(3)
            mode === :fail && i == 1 && error("the probe failed on purpose")
        end
        if mode === :need
            v = Vector{UInt8}(undef, kw.mb * 1_000_000); fill!(v, 0x01)
            sleep(0.2)
            return (; outcome = "complete", parts = kw.parts, check = Int(v[end]))
        elseif mode === :bloat
            keep = Vector{Vector{UInt8}}()
            while true
                v = Vector{UInt8}(undef, 50_000_000); fill!(v, 0x01); push!(keep, v)
                sleep(0.02)
            end
        elseif mode === :hang
            while !Teocalli.cancel_requested()
                sleep(0.05)
            end
            Teocalli.clear_cancel!()
            return (; outcome = "interrupted", parts = kw.parts)
        end
        return (; outcome = "complete", parts = kw.parts)
    end,
    outcome = r -> r.outcome, to_dict = r -> Dict{String,Any}("parts" => r.parts)))

# `:_store`: mode = :write puts a blob "big" (200 kB) and a blob "small" (10 B) into the store of its configuration; mode = :read reads them back, tries to write, and reports where it read them from.
register_invariant!(:_store, InvariantSpec(;
    kwargs = [:mode, :tag], required = [:mode], symbols = [:mode],
    run = function (input, kw, ctx)
        dir = ctx.exec.store
        if kw.mode === :write
            Teocalli.store_put!("big", fill(0x07, 200_000); dir, mode = ctx.exec.store_mode)
            Teocalli.store_put!("small", fill(0x03, 10); dir, mode = ctx.exec.store_mode)
            return (; outcome = "complete", info = Dict{String,Any}("wrote" => true))
        end
        info = Dict{String,Any}()
        for key in ("big", "small")
            data = Teocalli.store_get(key; dir)
            info[key] = Dict{String,Any}("bytes" => data === nothing ? -1 : length(data), "link" => islink(Teocalli.store_path(dir, key)))
        end
        info["refused"] = try Teocalli.store_put!("other", UInt8[1]; dir, mode = ctx.exec.store_mode); false catch e; e isa ArgumentError end
        info["local"] = startswith(dir, get(ENV, "TMPDIR", tempdir())) && occursin("teocalli-store-", dir)
        info["mode"] = String(ctx.exec.store_mode)
        return (; outcome = "complete", info)
    end,
    outcome = r -> r.outcome, to_dict = r -> r.info))

# `:_env`: reports the environment of the worker: the depot path and the offline flag.
register_invariant!(:_env, InvariantSpec(;
    kwargs = [:tag], run = (input, kw, ctx) -> (; outcome = "complete", info = Dict{String,Any}("depots" => copy(DEPOT_PATH), "offline" => get(ENV, "JULIA_PKG_OFFLINE", ""), "threads" => Threads.nthreads())),
    outcome = r -> r.outcome, to_dict = r -> r.info))
