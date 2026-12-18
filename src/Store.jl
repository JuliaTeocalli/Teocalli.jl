# SPDX-License-Identifier: GPL-3.0-or-later
# The local store: a directory of keyed blobs with a size cap and `clear_cache()`, where the saved K(pi, n) data are kept.
# Method: a content-addressed file per key (SHA-256 of the key), least recently used files evicted first (modification time, refreshed on every hit) when the cap is exceeded, atomic writes
# (a temporary file, then a rename); ref: Scratch.jl (the per-package scratch space, which is where the default directory is).

import Scratch

const STORE_MARKER = ".teocalli-store"

const TMP_COUNTER = Threads.Atomic{Int}(0)
"A suffix that no other temporary file of any process or thread of this program has: the process id, a counter and `.tmp` (the clock alone gave two threads the same name)."
unique_tmp_suffix() = string(getpid(), ".", Threads.atomic_add!(TMP_COUNTER, 1), ".tmp")

"""
    atomic_replace(tmp, dst)

Move `tmp` over `dst` in one step (`rename`; `mv(...; force = true)` removes the target first and a reader could see it missing). On Windows `MoveFileEx` fails with EBUSY, EPERM or EACCES when another process or task is replacing or has just replaced `dst`
at the same moment; that is transient, so the call is repeated for up to about 2 s. Elsewhere it is a plain `rename`. Method: rename(2) / MoveFileEx with MOVEFILE_REPLACE_EXISTING; ref: Microsoft, MoveFileEx, remarks. The test
`concurrent writers never leave a torn file` exercises it.
"""
function atomic_replace(tmp::AbstractString, dst::AbstractString)
    Sys.iswindows() || return Base.Filesystem.rename(tmp, dst)
    for attempt in 1:200
        try
            return Base.Filesystem.rename(tmp, dst)
        catch e
            (e isa Base.IOError && e.code in (Base.UV_EBUSY, Base.UV_EPERM, Base.UV_EACCES) && attempt < 200) || rethrow()
            sleep(0.01)
        end
    end
end

"""
    cache_dir(cfg = default_execution(); create = true) -> String

The directory of the local store: `cfg.store` if it is set, else the `store` scratch space of Teocalli (Scratch.jl: under `~/.julia/scratchspaces/`, removed with the package). Created, with a marker file
that `clear_cache` requires, unless `create = false`.
"""
function cache_dir(cfg::ExecutionConfig = default_execution(); create::Bool = true)
    dir = cfg.store === nothing ? Scratch.@get_scratch!("store") : String(cfg.store)
    if create
        mkpath(dir)
        marker = joinpath(dir, STORE_MARKER)
        isfile(marker) || write(marker, "a Teocalli store: `Teocalli.clear_cache()` empties it\n")
    end
    return dir
end

store_files(dir::AbstractString) = isdir(dir) ? [joinpath(dir, f) for f in readdir(dir) if endswith(f, ".bin")] : String[]

"""
    cache_size(dir = cache_dir()) -> Int

The bytes held by the store in `dir`.
"""
cache_size(dir::AbstractString = cache_dir()) = sum((filesize(f) for f in store_files(dir)); init = 0)

"""
    clear_cache(dir = cache_dir()) -> Int

Remove everything the store in `dir` holds; returns the bytes freed. A directory without the store's marker file is refused (so that a mistaken path is never emptied).
"""
function clear_cache(dir::AbstractString = cache_dir())
    isfile(joinpath(dir, STORE_MARKER)) || throw(ArgumentError("clear_cache: $dir is not a Teocalli store (no $STORE_MARKER file); nothing was removed"))
    freed = cache_size(dir)
    for f in store_files(dir)
        rm(f; force = true)
    end
    for f in readdir(dir)
        endswith(f, ".tmp") && rm(joinpath(dir, f); force = true)
    end
    return freed
end

store_path(dir::AbstractString, key::AbstractString) = joinpath(dir, bytes2hex(sha256(key)) * ".bin")

# Windows refuses to open a file in the instant another process or task replaces it (`SystemError`, "Permission denied"); the next attempt finds the new file. Elsewhere `read` is called once.
function read_retrying(path::AbstractString)
    Sys.iswindows() || return read(path)
    for attempt in 1:200
        try
            return read(path)
        catch e
            (e isa SystemError && attempt < 200) || rethrow()
            sleep(0.01)
        end
    end
end

"""
    store_put!(key, data; dir = cache_dir(), limit = DEFAULT_STORE_LIMIT) -> Bool

Store `data` (bytes) under `key`; an `ArgumentError` when the configuration in force has `store_mode = :readonly`. Afterwards the files of the store that were used least recently are removed until it is within `limit` bytes. Returns `false` (and stores nothing) if `data` alone is larger
than `limit`.
"""
function store_put!(key::AbstractString, data::AbstractVector{UInt8}; dir::AbstractString = cache_dir(), limit::Integer = DEFAULT_STORE_LIMIT, mode::Symbol = default_execution().store_mode)
    mode === :readonly && throw(ArgumentError("store_put!: the store is read-only (ExecutionConfig store_mode = :readonly, as for the compute jobs of a batch); nothing was written"))
    length(data) > limit && return false
    mkpath(dir)
    path = store_path(dir, key)
    tmp = path * "." * unique_tmp_suffix()
    write(tmp, data)
    atomic_replace(tmp, path)                           # an atomic replace (`mv(...; force = true)` removes the target first, and a reader could see it missing)
    evict!(dir, limit; keep = path)
    return true
end

"""
    store_get(key; dir = cache_dir()) -> Union{Nothing,Vector{UInt8}}

The bytes stored under `key`, or `nothing`. A hit makes the file the most recently used.
"""
function store_get(key::AbstractString; dir::AbstractString = cache_dir())
    path = store_path(dir, key)
    isfile(path) || return nothing
    data = read_retrying(path)
    default_execution().store_mode === :readonly || try touch(path) catch end
    return data
end

"""
    store_remove!(key; dir = cache_dir()) -> Bool

Remove the blob stored under `key` (a blob that failed its check); `true` if there was one.
"""
function store_remove!(key::AbstractString; dir::AbstractString = cache_dir())
    path = store_path(dir, key)
    isfile(path) || return false
    rm(path; force = true)
    return true
end

# remove the least recently used files (never `keep`) until the store is within `limit` bytes
function evict!(dir::AbstractString, limit::Integer; keep::AbstractString = "")
    files = store_files(dir)
    total = sum((filesize(f) for f in files); init = 0)
    total <= limit && return 0
    order = sort(files; by = f -> (mtime(f), f))
    freed = 0
    for f in order
        total <= limit && break
        f == keep && continue
        sz = filesize(f)
        rm(f; force = true)
        total -= sz; freed += sz
    end
    return freed
end

"""
    batch_scratch_dir() -> String

The default directory of a batch (`Teocalli.Batch.run_batch` without `root`): the `batch` scratch space of Teocalli (Scratch.jl).
"""
batch_scratch_dir() = Scratch.@get_scratch!("batch")
