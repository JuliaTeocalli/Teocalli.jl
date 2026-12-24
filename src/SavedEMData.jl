# SPDX-License-Identifier: GPL-3.0-or-later
# Saved data for K(pi, n): the memo tables of the nine named maps of the effective homology of K(pi_1, n) x ... x K(pi_s, n), kept in the store between runs.
#
# What is saved: for `E = K.effective_equivalence`, the stored results of the nine named maps (the differentials of `left_complex`, `top_complex`, `right_complex` and `f`, `g`, `h` of `left_reduction` and `right_reduction`) whose
# generators mean the same in every run, as generator -> terms of generators, never as ids (the ids of an open interner follow the order of first appearance and differ between
# runs). That is `right_complex.d` (the right-bottom complex is effective: its generators are its basis, in the same order every run) and `left_complex.d` (generators made of values only:
# group elements, degeneracy operators, vectors). The other seven touch `top_complex`, whose generators (`BiconeGenerator(tag, id)`) hold ids of other open interners, so by value they
# would mean something else in another run: they are not saved (`saved_stable`; a restored entry of one of them gives a BoundsError when it is recomputed).
# Entries have source degree at most D + 1, where D is the homology degree that was asked for (the chain of degree D + 1 is needed for H_D).
# Format `enc1`: one JSON header line (format name, encoding version, Teocalli major.minor, moduli, n, D, the sections with their sizes and generator types, the SHA-256
# of the body), then the body: little-endian Int64 words. Generators are encoded by their type (integers, symbols, vectors, structs field by field) and tabulated per side
# and degree in sorted order; entries are sorted; so the same content gives the same bytes. No `Serialization`.
# Method: a content-addressed blob store, keyed by (moduli, n, D, encoding version, Teocalli major.minor); loaded entries are checked on a sample (a recomputation with
# the memo bypassed); a blob that fails is removed. ref: none (a cache); the maps are those of the Eilenberg-Zilber effective homology of the product of the factors K(Z, n) and K(Z/m, n).

import JSON

const SAVED_ENCODING = 1
const SAVED_FORMAT = "teocalli-saved-em-data"

"The Teocalli version that keys a blob: major.minor (a patch release keeps its data)."
saved_version() = (v = pkgversion(@__MODULE__); v === nothing ? "0.0" : string(v.major, ".", v.minor))

# ---- the encoding of one generator ---------------------------------------------------------------------------------------------------------------------------

encode_generator!(w::Vector{Int64}, x::Integer) = (push!(w, Int64(x)); w)
encode_generator!(w::Vector{Int64}, x::Symbol) = (s = String(x); push!(w, length(codeunits(s))); for b in codeunits(s); push!(w, Int64(b)); end; w)
function encode_generator!(w::Vector{Int64}, x::AbstractVector)
    push!(w, length(x))
    for e in x
        encode_generator!(w, e)
    end
    return w
end
function encode_generator!(w::Vector{Int64}, x::T) where {T}
    (isstructtype(T) && !(x isa Function) && isconcretetype(T)) ||
        throw(ArgumentError("saved K(pi, n) data: no encoding for a generator of type $T (the encoding is closed: integers, symbols, vectors and plain structs of them)"))
    for f in fieldnames(T)
        encode_generator!(w, getfield(x, f))
    end
    return w
end

"The encoding of the generator `x` (a vector of Int64)."
encode_generator(x) = encode_generator!(Int64[], x)

# the generator of type `T` encoded in `w` from position `p`: (value, next position)
decode_generator(::Type{T}, w::AbstractVector{Int64}, p::Int) where {T<:Integer} = (T(w[p]), p + 1)
function decode_generator(::Type{Symbol}, w::AbstractVector{Int64}, p::Int)
    n = Int(w[p])
    return (Symbol(String(UInt8[UInt8(w[p + i]) for i in 1:n])), p + n + 1)
end
function decode_generator(::Type{Vector{E}}, w::AbstractVector{Int64}, p::Int) where {E}
    n = Int(w[p]); p += 1
    v = Vector{E}(undef, n)
    for i in 1:n
        v[i], p = decode_generator(E, w, p)
    end
    return (v, p)
end
function decode_generator(::Type{T}, w::AbstractVector{Int64}, p::Int) where {T}
    (isstructtype(T) && isconcretetype(T)) || throw(ArgumentError("saved K(pi, n) data: no decoding for the type $T"))
    vals = Any[]
    for i in 1:fieldcount(T)
        v, p = decode_generator(fieldtype(T, i), w, p)
        push!(vals, v)
    end
    return (T(vals...), p)
end

# ---- the sections: one per named map ------------------------------------------------------------------------------------------------------------------------

"""
    SavedSection

The saved results of one map: `entries[(n, encoded source generator)] = [encoded target generator => coefficient, ...]` (terms sorted by the encoding), results of source degree `n`
and degree `n + degree`. `src` and `tgt` are the types of the generators, as strings.
"""
mutable struct SavedSection
    name::String
    degree::Int
    src::String
    tgt::String
    entries::Dict{Tuple{Int,Vector{Int64}},Vector{Pair{Vector{Int64},Int}}}
end
SavedSection(name, degree, src, tgt) = SavedSection(String(name), Int(degree), String(src), String(tgt), Dict{Tuple{Int,Vector{Int64}},Vector{Pair{Vector{Int64},Int}}}())

const SAVED_MAPS = ("lbcc.d", "tcc.d", "rbcc.d", "lrdct.f", "lrdct.g", "lrdct.h", "rrdct.f", "rrdct.g", "rrdct.h")

gmodule(x::GradedModule) = x
gmodule(x) = x.graded_module
gtype(::Interner{G}) where {G} = G

# (name, memo, source module, target module, degree of the map, the complex or morphism) of each of the nine maps of `E`
function saved_maps(E)
    ms = Any[]
    for (nm, C) in (("lbcc.d", E.left_complex), ("tcc.d", E.top_complex), ("rbcc.d", E.right_complex))
        push!(ms, (nm, C.memo, C.graded_module, C.graded_module, -1, C))
    end
    for (r, R) in (("lrdct", E.left_reduction), ("rrdct", E.right_reduction)), (f, m) in (("f", R.f), ("g", R.g), ("h", R.h))
        push!(ms, ("$r.$f", m.memo, gmodule(m.source), gmodule(m.target), m.degree, m))
    end
    return ms
end

# generators made of values only (no id of another interner inside): integers, symbols, vectors, and the simplicial-group types AbstractSimplex, ClassifyingSimplex, ProductSimplex over them
value_only(::Type{<:Integer}) = true
value_only(::Type{Symbol}) = true
value_only(::Type{<:AbstractVector{T}}) where {T} = value_only(T)
value_only(::Type{AbstractSimplex{G}}) where {G} = value_only(G)
value_only(::Type{ClassifyingSimplex{G}}) where {G} = value_only(G)
value_only(::Type{ProductSimplex{G,H}}) where {G,H} = value_only(G) && value_only(H)
value_only(::Type) = false

"""
    saved_stable(source, target) -> Bool

Whether the results of a map between these graded modules can be saved by value: each end is effective (its generators are its basis, in a fixed order; a generator that
names an id of another interner names one of an effective complex) or has generators made of values only (`value_only`).
"""
function saved_stable(sg::GradedModule, tg::GradedModule)
    ok(M) = is_effective(M) || value_only(gtype(interner(M, max(M.mindeg, 0))))
    return ok(sg) && ok(tg)
end

"The maps of `E` whose results can be saved (`saved_stable`)."
saved_stable_maps(E) = [m for m in saved_maps(E) if saved_stable(m[3], m[4])]

"""
    saved_extract(K, D) -> Vector{SavedSection}

The stored results of the stable maps of `K.effective_equivalence` (`saved_stable_maps`) with source degree at most `D + 1`, as sections (generators, not ids).
"""
function saved_extract(K, D::Integer)
    out = SavedSection[]
    for (nm, memo, sg, tg, degree, _) in saved_stable_maps(K.effective_equivalence)
        sec = SavedSection(nm, degree, string(gtype(interner(sg, max(sg.mindeg, 0)))), string(gtype(interner(tg, max(tg.mindeg, 0)))))
        sc = Dict{Tuple{Int,Int32},Vector{Int64}}()          # (degree, id) -> encoding, per side
        tc = Dict{Tuple{Int,Int32},Vector{Int64}}()
        memo_each(memo) do n, id, c
            (n <= D + 1 && n + degree >= tg.mindeg && n >= sg.mindeg) || return          # a result below the lowest degree is the zero of nothing: not saved
            si = interner(sg, n); ti = interner(tg, n + degree)
            sk = get!(() -> encode_generator(generator(si, id)), sc, (n, Int32(id)))
            ts = Pair{Vector{Int64},Int}[]
            for (i, k) in terms(c)
                push!(ts, get!(() -> encode_generator(generator(ti, i)), tc, (n + degree, Int32(i))) => k)
            end
            sort!(ts; by = first)
            sec.entries[(n, sk)] = ts
        end
        push!(out, sec)
    end
    return out
end

# ---- the bytes -------------------------------------------------------------------------------------------------------------------------------------------------

function section_words(sec::SavedSection)
    srcs = Dict{Int,Set{Vector{Int64}}}(); tgts = Dict{Int,Set{Vector{Int64}}}()
    for ((n, s), ts) in sec.entries
        push!(get!(() -> Set{Vector{Int64}}(), srcs, n), s)
        for (t, _) in ts
            push!(get!(() -> Set{Vector{Int64}}(), tgts, n + sec.degree), t)
        end
    end
    w = Int64[]
    index = (Dict{Int,Dict{Vector{Int64},Int}}(), Dict{Int,Dict{Vector{Int64},Int}}())
    for (side, tabs) in enumerate((srcs, tgts))
        push!(w, length(tabs))
        for d in sort!(collect(keys(tabs)))
            gs = sort!(collect(tabs[d]))
            push!(w, d, length(gs))
            ix = index[side][d] = Dict{Vector{Int64},Int}()
            for (k, g) in enumerate(gs)
                ix[g] = k
                push!(w, length(g)); append!(w, g)
            end
        end
    end
    keys_sorted = sort!(collect(keys(sec.entries)))
    push!(w, length(keys_sorted))
    for key in keys_sorted
        n, s = key
        ts = sec.entries[key]
        push!(w, n, index[1][n][s], length(ts))
        for (t, k) in ts
            push!(w, index[2][n + sec.degree][t], k)
        end
    end
    return w
end

"""
    encode_saved(sections, moduli, n, D) -> Vector{UInt8}

The blob: a JSON header line and the body (little-endian Int64 words). The same sections give the same bytes.
"""
function encode_saved(secs::AbstractVector{SavedSection}, moduli::AbstractVector{<:Integer}, n::Integer, D::Integer)
    words = Vector{Int64}[section_words(s) for s in secs]
    body = Int64[]
    for w in words
        append!(body, w)
    end
    bytes = reinterpret(UInt8, htol.(body))
    hdr = Dict{String,Any}("format" => SAVED_FORMAT, "encoding" => SAVED_ENCODING, "teocalli" => saved_version(), "moduli" => Int[moduli...], "n" => Int(n), "D" => Int(D),
                           "sections" => Any[Dict{String,Any}("name" => s.name, "degree" => s.degree, "src" => s.src, "tgt" => s.tgt, "entries" => length(s.entries), "words" => length(w))
                                             for (s, w) in zip(secs, words)],
                           "body_words" => length(body), "body_sha256" => bytes2hex(sha256(bytes)))
    return vcat(Vector{UInt8}(codeunits(canonical_json(hdr) * "\n")), Vector{UInt8}(bytes))
end

"The failure of a blob that cannot be used: it is removed and K is built from scratch."
struct SavedDataError <: Exception
    msg::String
end
Base.showerror(io::IO, e::SavedDataError) = print(io, "SavedDataError: ", e.msg)

"""
    decode_saved(data) -> (header, sections)

The sections of a blob. Throws `SavedDataError` when the format, the encoding version, the lengths or the SHA-256 of the body do not match.
"""
function decode_saved(data::AbstractVector{UInt8})
    nl = findfirst(==(UInt8('\n')), data)
    nl === nothing && throw(SavedDataError("no header line"))
    hdr = try JSON.parse(String(data[1:nl - 1])) catch; throw(SavedDataError("the header is not JSON")) end
    get(hdr, "format", nothing) == SAVED_FORMAT || throw(SavedDataError("not a saved K(pi, n) blob"))
    get(hdr, "encoding", nothing) == SAVED_ENCODING || throw(SavedDataError("encoding version $(get(hdr, "encoding", nothing)), expected $SAVED_ENCODING"))
    body = @view data[nl + 1:end]
    (length(body) == 8 * Int(hdr["body_words"])) || throw(SavedDataError("the body has $(length(body)) bytes, the header says $(8 * Int(hdr["body_words"]))"))
    bytes2hex(sha256(body)) == String(hdr["body_sha256"]) || throw(SavedDataError("the SHA-256 of the body does not match the header"))
    w = ltoh.(reinterpret(Int64, Vector{UInt8}(body)))
    secs = SavedSection[]
    p = 1
    try
        for s in hdr["sections"]
            sec = SavedSection(String(s["name"]), Int(s["degree"]), String(s["src"]), String(s["tgt"]))
            stop = p + Int(s["words"]) - 1
            tabs = (Dict{Int,Vector{Vector{Int64}}}(), Dict{Int,Vector{Vector{Int64}}}())
            for side in 1:2
                nt = Int(w[p]); p += 1
                for _ in 1:nt
                    d = Int(w[p]); ng = Int(w[p + 1]); p += 2
                    gs = Vector{Vector{Int64}}(undef, ng)
                    for k in 1:ng
                        len = Int(w[p]); gs[k] = w[p + 1:p + len]; p += len + 1
                    end
                    tabs[side][d] = gs
                end
            end
            ne = Int(w[p]); p += 1
            for _ in 1:ne
                n = Int(w[p]); si = Int(w[p + 1]); nt = Int(w[p + 2]); p += 3
                ts = Vector{Pair{Vector{Int64},Int}}(undef, nt)
                for k in 1:nt
                    ts[k] = tabs[2][n + sec.degree][Int(w[p])] => Int(w[p + 1]); p += 2
                end
                sec.entries[(n, tabs[1][n][si])] = ts
            end
            p == stop + 1 || throw(SavedDataError("section $(sec.name) has $(p - 1 - (stop - Int(s["words"]))) words, the header says $(Int(s["words"]))"))
            push!(secs, sec)
        end
    catch e
        e isa SavedDataError && rethrow()
        throw(SavedDataError("the body does not parse ($(sprint(showerror, e)))"))
    end
    return hdr, secs
end

"Merge `b` into `a` (same maps): the entries of `b` that `a` lacks are added; returns the number added and the number that disagree with `a` (they are kept as in `a`)."
function merge_saved!(a::AbstractVector{SavedSection}, b::AbstractVector{SavedSection})
    added = 0; conflicts = 0
    bn = Dict(s.name => s for s in b)
    for s in a
        t = get(bn, s.name, nothing)
        t === nothing && continue
        (t.degree == s.degree && t.src == s.src && t.tgt == s.tgt) || throw(SavedDataError("section $(s.name): the generator types or the degree differ"))
        for (k, v) in t.entries
            old = get(s.entries, k, nothing)
            if old === nothing
                s.entries[k] = v; added += 1
            elseif old != v
                conflicts += 1
            end
        end
    end
    return added, conflicts
end

# ---- keys and the index ---------------------------------------------------------------------------------------------------------------------------------------

saved_moduli_key(moduli) = join(Int.(moduli), ",")
saved_key(moduli, n, D) = string("em/", count(iszero, moduli), "/", saved_moduli_key(moduli), "/", n, "/D", D, "/enc", SAVED_ENCODING, "/v", saved_version())
saved_index_key(moduli, n) = string("em-index/", saved_moduli_key(moduli), "/", n, "/enc", SAVED_ENCODING, "/v", saved_version())

function saved_index(moduli, n; dir)
    b = store_get(saved_index_key(moduli, n); dir)
    b === nothing && return Int[]
    try
        return sort!(Int[x for x in JSON.parse(String(b))["D"]])
    catch
        return Int[]
    end
end
saved_index_put!(moduli, n, Ds; dir, limit, mode) = store_put!(saved_index_key(moduli, n), Vector{UInt8}(codeunits(canonical_json(Dict{String,Any}("D" => sort!(unique(Int[Ds...]))))));
                                                               dir, limit, mode)

# ---- loading ----------------------------------------------------------------------------------------------------------------------------------------------------

# the decoded entries of the sections, as (memo, degree, id, combination), interning the generators (ids are those of this run)
function saved_stage(K, secs)
    maps = Dict(m[1] => m for m in saved_stable_maps(K.effective_equivalence))
    staged = Any[]
    for sec in secs
        m = get(maps, sec.name, nothing)
        m === nothing && throw(SavedDataError("the blob has a section $(sec.name) that K does not"))
        _, memo, sg, tg, degree, obj = m
        (degree == sec.degree && sec.src == string(gtype(interner(sg, max(sg.mindeg, 0)))) && sec.tgt == string(gtype(interner(tg, max(tg.mindeg, 0))))) ||
            throw(SavedDataError("section $(sec.name): the generator types or the degree differ from this version's"))
        for ((n, s), ts) in sec.entries
            n + sec.degree < tg.mindeg && continue
            (obj isa ChainComplex ? n <= obj.maxdeg : n <= obj.source.maxdeg) || continue
            si = interner(sg, n); ti = interner(tg, n + degree)
            sgn, _ = decode_generator(gtype(si), s, 1)
            id = try intern!(si, sgn) catch e; throw(SavedDataError("section $(sec.name): a source generator of degree $n is not a generator of K ($(sprint(showerror, e)))")) end
            ids = Int32[]; coefficients = Int[]
            for (t, k) in ts
                tgn, _ = decode_generator(gtype(ti), t, 1)
                push!(ids, try intern!(ti, tgn) catch e; throw(SavedDataError("section $(sec.name): a target generator of degree $(n + degree) is not a generator of K ($(sprint(showerror, e)))")) end)
                push!(coefficients, k)
            end
            push!(staged, (sec.name, memo, obj, n, Int(id), combination_from_terms(n + degree, ids, coefficients)))
        end
    end
    return staged
end

# the result of the map with the memo bypassed
function saved_recompute(obj, n::Int, id::Int)
    if obj isa ChainComplex
        return diff_compute(obj, n, id)
    else
        obj.strategy === :generator || return nothing
        return obj.rule(n, Int32(id))::Combination
    end
end

function saved_terms(obj, c::Combination)
    I = interner(obj isa ChainComplex ? obj.graded_module : gmodule(obj.target), c.degree)
    return Dict(generator(I, i) => k for (i, k) in terms(c))
end

"""
    saved_verify(staged, mode, seed) -> (checked, bad)

Recompute entries with the memo bypassed and compare: all of them (`:all`), a fixed-seed sample of at least 32 per map (`:sampled`, all of a map that has fewer), none (`:off`).
`bad` is the first disagreement, or `nothing`.
"""
function saved_verify(staged, mode::Symbol, seed::UInt64)
    mode === :off && return 0, nothing
    rng = Random.Xoshiro(seed)
    byname = Dict{String,Vector{Int}}()
    for (i, e) in enumerate(staged)
        push!(get!(() -> Int[], byname, e[1]), i)
    end
    pick = Int[]
    for name in sort!(collect(keys(byname)))
        idx = byname[name]
        if mode === :all || length(idx) <= 32
            append!(pick, idx)
        else
            append!(pick, idx[Random.randperm(rng, length(idx))[1:32]])
        end
    end
    sort!(pick)
    checked = 0
    for i in pick
        name, memo, obj, n, id, c = staged[i]
        r = saved_recompute(obj, n, id)
        r === nothing && continue
        check_budget("verifying saved K(pi, n) data")
        checked += 1
        if saved_terms(obj, r) != saved_terms(obj, c)
            return checked, (name = name, degree = n, id = id)
        end
    end
    return checked, nothing
end

"The result of a load or a save, for the record of a run (`saved_data`)."
saved_info(; kw...) = Dict{String,Any}(String(k) => v for (k, v) in kw)

"""
    load_em_data!(K, moduli, n, D; exec = default_execution()) -> Dict

Fill the memo tables of `K.effective_equivalence` from the smallest blob with `D' >= D` of the store, after checking its SHA-256 and a sample of its entries (`exec.store_verify`).
`status`: `"absent"` (nothing saved), `"loaded"`, or `"removed"` (the blob failed a check: it is removed, `"rejected"` in a read-only store, and `K` is as built). Does nothing unless `exec.saved_em_data`.
"""
function load_em_data!(K, moduli::AbstractVector{<:Integer}, n::Integer, D::Integer; exec::ExecutionConfig = default_execution())
    exec.saved_em_data || return saved_info(status = "off")
    dir = cache_dir(exec)
    Ds = saved_index(moduli, n; dir)
    i = findfirst(>=(D), Ds)
    i === nothing && return saved_info(status = "absent", requested_D = Int(D))
    Dsaved = Ds[i]
    key = saved_key(moduli, n, Dsaved)
    data = store_get(key; dir)
    data === nothing && return saved_info(status = "absent", requested_D = Int(D))
    info = saved_info(status = "loaded", key = key, requested_D = Int(D), saved_D = Dsaved, verify = String(exec.store_verify))
    try
        hdr, secs = decode_saved(data)
        info["sha256"] = String(hdr["body_sha256"])
        (Int(hdr["n"]) == n && Int[x for x in hdr["moduli"]] == Int.(moduli)) || throw(SavedDataError("the blob is for another (moduli, n)"))
        staged = saved_stage(K, secs)
        checked, bad = saved_verify(staged, exec.store_verify, parse(UInt64, String(hdr["body_sha256"])[1:15]; base = 16))
        bad === nothing || throw(SavedDataError("entry of $(bad.name), degree $(bad.degree), id $(bad.id) differs from a recomputation"))
        added = 0
        for (_, memo, _, nn, id, c) in staged
            memo_restore!(memo, nn, id, c) && (added += 1)
        end
        info["entries"] = length(staged); info["restored"] = added; info["verified_entries"] = checked
    catch e
        e isa SavedDataError || rethrow()
        if exec.store_mode === :readonly                                  # a read-only store is not changed: the blob is only not used
            info["status"] = "rejected"
        else
            store_remove!(key; dir)
            saved_index_put!(moduli, n, filter(!=(Dsaved), Ds); dir, limit = exec.store_limit, mode = exec.store_mode)
            info["status"] = "removed"
        end
        info["reason"] = e.msg
    end
    return info
end

# ---- saving -----------------------------------------------------------------------------------------------------------------------------------------------------

"""
    save_em_data!(K, moduli, n, D; exec = default_execution()) -> Dict

Write the stored results of the maps of `K.effective_equivalence` that `saved_stable` allows (`right_complex.d`, `left_complex.d`) (source degree up to `D + 1`) to the store, merged with what is there: the blob of the smallest saved `D' >= D` is extended
(under its own key); with none, the new blob is `D` and absorbs the smaller ones. Does nothing unless `exec.saved_em_data`; `store_mode = :readonly` refuses (`status = "readonly"`).
Tables that take more than 1 GiB of memory are not saved, nor a blob over `store_limit` (`status = "too_large"`).
"""
function save_em_data!(K, moduli::AbstractVector{<:Integer}, n::Integer, D::Integer; exec::ExecutionConfig = default_execution())
    exec.saved_em_data || return saved_info(status = "off")
    exec.store_mode === :readonly && return saved_info(status = "readonly")
    dir = cache_dir(exec)
    est = sum(m[2].bytes for m in saved_stable_maps(K.effective_equivalence); init = 0)
    est > 1 * GiB && return saved_info(status = "too_large", estimated_bytes = est)          # the tables are copied to the encoding: not when they take more than a GiB of memory
    secs = saved_extract(K, D)
    sum(length(s.entries) for s in secs; init = 0) == 0 && return saved_info(status = "empty")
    Ds = saved_index(moduli, n; dir)
    i = findfirst(>=(D), Ds)
    Dtop = i === nothing ? Int(D) : Ds[i]
    absorbed = Int[]
    conflicts = 0; added_old = 0
    for Dk in Ds
        (Dk == Dtop || Dk < Dtop && i === nothing) || continue
        data = store_get(saved_key(moduli, n, Dk); dir)
        data === nothing && continue
        try
            _, old = decode_saved(data)
            a, c = merge_saved!(secs, old); added_old += a; conflicts += c
            Dk != Dtop && push!(absorbed, Dk)
        catch e
            e isa SavedDataError || rethrow()
            store_remove!(saved_key(moduli, n, Dk); dir)                           # a damaged blob is replaced by this run's data
        end
    end
    bytes = encode_saved(secs, moduli, n, Dtop)
    key = saved_key(moduli, n, Dtop)
    ok = store_put!(key, bytes; dir, limit = exec.store_limit, mode = exec.store_mode)
    ok || return saved_info(status = "too_large", bytes = length(bytes))
    for Dk in absorbed
        store_remove!(saved_key(moduli, n, Dk); dir)
    end
    saved_index_put!(moduli, n, vcat(filter(x -> !(x in absorbed), Ds), Dtop); dir, limit = exec.store_limit, mode = exec.store_mode)
    return saved_info(status = "saved", key = key, D = Dtop, bytes = length(bytes), entries = sum(length(s.entries) for s in secs),
                      sha256 = bytes2hex(sha256(@view bytes[findfirst(==(UInt8('\n')), bytes) + 1:end])), conflicts = conflicts)
end

# ---- the hooks ----------------------------------------------------------------------------------------------------------------------------------------------------

"""
    SavedRun

The saved data of one run (`with_saved_em_data`): the spaces that were loaded, saved when the run ends.
"""
mutable struct SavedRun
    exec::ExecutionConfig
    D::Int
    spaces::Vector{Any}                     # (K, moduli, n)
    infos::Vector{Dict{String,Any}}
    lock::ReentrantLock
end
const SAVED_RUN = Base.ScopedValues.ScopedValue{Union{Nothing,SavedRun}}(nothing)

"""
    saved_attach!(K, moduli, n)

Called where a tower or a `em_homology` call takes `K = fibre_kspace(moduli, n)`: loads the saved data into `K` (once per run) when the run in force has `saved_em_data`.
"""
function saved_attach!(K, moduli::AbstractVector{<:Integer}, n::Integer)
    r = SAVED_RUN[]
    r === nothing && return nothing
    lock(r.lock) do
        any(s -> s[1] === K, r.spaces) && return nothing
        push!(r.spaces, (K, Int[moduli...], Int(n)))
        info = load_em_data!(K, moduli, n, r.D; exec = r.exec)
        info["moduli"] = Int[moduli...]; info["n"] = Int(n); info["phase"] = "load"
        push!(r.infos, info)
    end
    return nothing
end

"""
    with_saved_em_data(f, exec, D) -> (value, infos)

Run `f()` with the saved data of `exec` in force (no effect unless `exec.saved_em_data`): every K that `saved_attach!` meets is loaded, and saved when `f` ends, also if it throws.
`infos` are the records of loads and saves for the result of the run.
"""
function with_saved_em_data(f, exec::ExecutionConfig, D::Integer)
    exec.saved_em_data || return f(), Dict{String,Any}[]
    r = SavedRun(exec, Int(D), Any[], Dict{String,Any}[], ReentrantLock())
    local v
    try
        v = Base.ScopedValues.with(f, SAVED_RUN => r)
    finally
        for (K, moduli, n) in r.spaces
            info = try save_em_data!(K, moduli, n, D; exec) catch e; saved_info(status = "save_failed", reason = sprint(showerror, e)) end
            info["moduli"] = moduli; info["n"] = n; info["phase"] = "save"
            push!(r.infos, info)
        end
    end
    return v, r.infos
end
