# SPDX-License-Identifier: GPL-3.0-or-later
# Shared data on a cluster. The saved K(pi,n) store is built by its own pass (`build_store_pass`: the jobs that write it, with `store_mode = :readwrite`; Store.jl writes by
# atomic rename), and is read-only for the compute jobs (`run_batch(...; store = dir)`: `store_mode = :readonly`, `store_put!` refuses). At worker start the items of the store that are large (default
# 64 MiB) are copied to node-local scratch (`$TMPDIR`), the others are linked there, and the worker's jobs run with the local directory as their store, so a big blob crosses the shared file system once
# per worker, not once per job.
# Method: build pass, then read-only use; large items staged to local scratch; ref: rename(2) (atomic replace), Slurm "Job Arrays" / node-local $TMPDIR convention.

"""
    stage_store(shared, local; threshold = LOCAL_COPY_THRESHOLD) -> NamedTuple

Make `local` a store directory with the contents of the store `shared`: files of at least `threshold` bytes are copied (through a temporary file and a rename), smaller ones and the marker are
linked to the shared file (a copy where links are not available). `(copied, linked, bytes)`.
"""
function stage_store(shared::AbstractString, local_dir::AbstractString; threshold::Integer = LOCAL_COPY_THRESHOLD)
    isdir(shared) || throw(ArgumentError("stage_store: $shared is not a directory"))
    mkpath(local_dir)
    copied = 0; linked = 0; bytes = 0
    for f in readdir(shared)
        src = joinpath(shared, f); dst = joinpath(local_dir, f)
        isfile(src) || continue
        endswith(f, ".tmp") && continue
        sz = filesize(src)
        if f != Teocalli.STORE_MARKER && sz >= threshold
            tmp = string(dst, ".", Teocalli.unique_tmp_suffix())
            cp(src, tmp; force = true)
            Teocalli.atomic_replace(tmp, dst)
            copied += 1; bytes += sz
        else
            rm(dst; force = true)
            try symlink(src, dst) catch; cp(src, dst; force = true) end
            linked += 1
        end
    end
    return (; copied, linked, bytes)
end

"The classes with `store` as their store directory and `mode` (`:readonly` for compute jobs, `:readwrite` for the pass that builds it)."
with_store(classes::AbstractVector{MemoryClass}, store::AbstractString, mode::Symbol) =
    MemoryClass[MemoryClass(c.name, with_fields(c.exec; store = String(store), store_mode = mode); time = c.time) for c in classes]

"""
    build_store_pass(jobs; store, classes = nothing, root = nothing, kw...) -> BatchSummary

Run the jobs that write the shared store `store` (read-write), as a batch of their own under `<root>/store-pass`; the compute jobs then run with `run_batch(...; store = store)`, which makes the store
read-only for them. `kw` are those of `run_batch`.
"""
function build_store_pass(jobs; store::AbstractString, classes::Union{Nothing,AbstractVector{MemoryClass}} = nothing, exec::Union{Nothing,ExecutionConfig} = nothing,
                          root::Union{Nothing,AbstractString} = nothing, backend::Backend = LocalBackend(), kw...)
    cls = classes !== nothing ? collect(classes) : backend_classes(backend) !== nothing ? backend_classes(backend) : [MemoryClass("default", exec === nothing ? ExecutionConfig() : exec)]
    mkpath(store)
    isfile(joinpath(store, Teocalli.STORE_MARKER)) || write(joinpath(store, Teocalli.STORE_MARKER), "a Teocalli store: `Teocalli.clear_cache()` empties it\n")
    r = joinpath(root === nothing ? default_batch_root() : String(root), "store-pass")
    return run_batch(jobs; backend, classes = with_store(cls, store, :readwrite), root = r, kw...)
end

"The staging a worker does at start: `TEOCALLI_SHARED_STORE` names the shared store, `TEOCALLI_LOCAL_COPY_THRESHOLD` the size from which items are copied. Returns the local directory, or `nothing`."
function stage_worker_store!(env::AbstractDict = ENV)
    shared = get(env, "TEOCALLI_SHARED_STORE", "")
    isempty(shared) && return nothing
    threshold = parse(Int, get(env, "TEOCALLI_LOCAL_COPY_THRESHOLD", string(LOCAL_COPY_THRESHOLD)))
    base = get(env, "TMPDIR", tempdir())
    dir = joinpath(base, string("teocalli-store-", getpid()))
    stage_store(shared, dir; threshold)
    atexit(() -> rm(dir; recursive = true, force = true))
    return dir
end
