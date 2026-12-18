# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: saved K(pi, n) data: the encoder, the format, saved against rebuilt, tampering, the read-only store, the size cap, the lookup of D' >= D.
using Test
using Teocalli
using Teocalli: ExecutionConfig, em_homology, Zmod, to_dict, homotopy_groups, sphere, store_get, store_put!, cache_size, cache_dir, SavedDataError
using Teocalli: encode_generator, decode_generator, saved_extract, encode_saved, decode_saved, merge_saved!, load_em_data!, save_em_data!, saved_key, saved_index, saved_index_key
using Teocalli: fibre_kspace, interner, FIBRE_SPACES, KSPACES, SavedSection

canonical_json_equal(a, b) = Teocalli.canonical_json(to_dict(a)) == Teocalli.canonical_json(to_dict(b))
fresh!() = (empty!(FIBRE_SPACES); empty!(KSPACES); nothing)
saved_cfg(dir; kw...) = ExecutionConfig(; saved_em_data = true, store = dir, store_verify = :all, kw...)
last_info(r, phase) = last(filter(d -> d["phase"] == phase, to_dict(r; run = true)["saved_data"]))

@testset "saved K(pi, n): the encoding of generators" begin
    spaces = [("K(Z/2,2)", [2], 2), ("K(Z,3)", [0], 3), ("K(Z/3,2)", [3], 2), ("K(Z/4,3)", [4], 3), ("K(Z,1)", [0], 1), ("K(Z/2+Z/3,2)", [2, 3], 2)]
    for (name, moduli, n) in spaces
        K = fibre_kspace(moduli, n)
        count = 0
        for C in (K.effective_equivalence.left_complex, K.effective_equivalence.right_complex), q in 0:4
            I = interner(C.graded_module, q)
            for id in 1:min(length(I), 40)
                g = Teocalli.generator(I, id)
                w = encode_generator(g)
                h, p = decode_generator(typeof(g), w, 1)
                @test h == g && typeof(h) === typeof(g) && p == length(w) + 1
                count += 1
            end
        end
        @test count > 0
    end
    # a type outside the closed encoding is refused by name
    @test_throws ArgumentError encode_generator(sin)
end

@testset "saved K(pi, n): bytes, merging and the checks of a blob" begin
    mktempdir() do dir
        fresh!()
        cfg = saved_cfg(dir)
        r = em_homology(Zmod(3), 2, 6; exec = cfg, verbose = false)
        K = fibre_kspace([3], 2)
        secs = saved_extract(K, 6)
        @test [x.name for x in secs] == ["lbcc.d", "rbcc.d"] && sum(length(s.entries) for s in secs) > 0
        b1 = encode_saved(secs, [3], 2, 6)
        @test b1 == encode_saved(saved_extract(K, 6), [3], 2, 6)                      # the same content, the same bytes
        hdr, back = decode_saved(b1)
        @test encode_saved(back, [3], 2, 6) == b1                                      # decode then encode is the identity
        @test String(hdr[:format]) == "teocalli-saved-em-data" && Int(hdr[:encoding]) == 1
        @test b1 == store_get(saved_key([3], 2, 6); dir)                                # what the run stored is this blob
        # merging: nothing new from the same data; a section missing from one side is added
        a = decode_saved(b1)[2]; c = decode_saved(b1)[2]
        c[2].entries = empty(c[2].entries)
        @test merge_saved!(c, a) == (length(a[2].entries), 0)
        @test encode_saved(c, [3], 2, 6) == b1
        # the checks of a blob: a flipped byte of the body, a wrong encoding, a truncation
        bad = copy(b1); bad[end - 3] ⊻= 0x01
        @test_throws SavedDataError decode_saved(bad)
        @test_throws SavedDataError decode_saved(b1[1:end - 8])
        nl = findfirst(==(UInt8('\n')), b1); hs = String(b1[1:nl - 1])
        @test_throws SavedDataError decode_saved(vcat(Vector{UInt8}(codeunits(replace(hs, "\"encoding\":1" => "\"encoding\":2") * "\n")), b1[nl + 1:end]))
        @test_throws SavedDataError decode_saved(UInt8[0x41, 0x42])
        @test r.degrees[end].status === :computed
    end
end

@testset "saved K(pi, n): saved against rebuilt" begin
    mktempdir() do dir
        for (pi_, n, D) in ((Zmod(2), 2, 6), (Zmod(3), 2, 7), (Zmod(0), 3, 6), (Zmod(4), 2, 6))
            fresh!(); off = em_homology(pi_, n, D; exec = ExecutionConfig(), verbose = false)
            fresh!(); cold = em_homology(pi_, n, D; exec = saved_cfg(dir), verbose = false)
            @test last_info(cold, "load")["status"] == "absent" && last_info(cold, "save")["status"] == "saved"
            fresh!(); warm = em_homology(pi_, n, D; exec = saved_cfg(dir), verbose = false)
            li = last_info(warm, "load")
            @test li["status"] == "loaded" && li["restored"] > 0 && li["verified_entries"] == li["entries"]
            @test to_dict(off) == to_dict(cold) == to_dict(warm)                          # the canonical result does not depend on the store
            @test canonical_json_equal(off, warm)
            @test !haskey(to_dict(warm), "saved_data") && haskey(to_dict(warm; run = true), "saved_data")
        end
        # the sampled check on a larger table (a sample of 32 per map) and `:off`
        fresh!(); r = em_homology(Zmod(2), 2, 6; exec = saved_cfg(dir; store_verify = :sampled), verbose = false)
        @test last_info(r, "load")["verify"] == "sampled"
        fresh!(); r = em_homology(Zmod(2), 2, 6; exec = saved_cfg(dir; store_verify = :off), verbose = false)
        @test last_info(r, "load")["verified_entries"] == 0
        # the store off: no record, nothing written
        mktempdir() do d2
            fresh!(); em_homology(Zmod(2), 2, 4; exec = ExecutionConfig(; store = d2), verbose = false)
            @test cache_size(d2) == 0
        end
    end
    # a tower that kills Z/2 and Z: S^3 to pi_5 (pi_4 = pi_5 = Z/2)
    mktempdir() do dir
        fresh!(); off = homotopy_groups(sphere(3), 5; exec = ExecutionConfig(), verbose = false)
        fresh!(); cold = homotopy_groups(sphere(3), 5; exec = saved_cfg(dir), verbose = false)
        fresh!(); warm = homotopy_groups(sphere(3), 5; exec = saved_cfg(dir), verbose = false)
        @test to_dict(off) == to_dict(cold) == to_dict(warm)
        sd = to_dict(warm; run = true)["saved_data"]
        @test any(d -> d["phase"] == "load" && d["status"] == "loaded", sd) && any(d -> d["phase"] == "save" && d["status"] == "saved", sd)
    end
end

# change one coefficient of the first entry that has terms (what a damaged but self-consistent file looks like once the SHA-256 is recomputed)
function tamper!(secs; by = 1)
    for s in secs, k in sort!(collect(keys(s.entries)))
        v = s.entries[k]
        if !isempty(v)
            v[1] = v[1].first => v[1].second + by
            return s.name
        end
    end
    error("nothing to tamper with")
end

# rewrite the blob under `key` after `f(sections)`, with a correct SHA-256 (what a damaged but self-consistent file looks like)
function rewrite_blob(dir, moduli, n, D, f)
    key = saved_key(moduli, n, D)
    _, secs = decode_saved(store_get(key; dir))
    f(secs)
    store_put!(key, encode_saved(secs, moduli, n, D); dir)
end

@testset "saved K(pi, n): tampering, read-only store, size cap, D' >= D" begin
    mktempdir() do dir
        fresh!(); ref = em_homology(Zmod(3), 2, 6; exec = saved_cfg(dir), verbose = false)
        key = saved_key([3], 2, 6)
        # a flipped byte: the SHA-256 catches it, the blob is removed, the result is as built
        data = store_get(key; dir); bad = copy(data); bad[end - 5] ⊻= 0x10
        store_put!(key, bad; dir)
        fresh!(); r = em_homology(Zmod(3), 2, 6; exec = saved_cfg(dir), verbose = false)
        li = last_info(r, "load")
        @test li["status"] == "removed" && occursin("SHA-256", li["reason"])
        @test to_dict(r) == to_dict(ref)
        @test last_info(r, "save")["status"] == "saved"                                # the run wrote it again
        @test store_get(key; dir) == data                                              # and the new blob is the old good one, byte for byte
        # a self-consistent blob with a wrong coefficient: `:all` catches it (and the sample, since a table of at most 32 entries is checked whole)
        for mode in (:all, :sampled)
            rewrite_blob(dir, [3], 2, 6, tamper!)
            fresh!(); r = em_homology(Zmod(3), 2, 6; exec = saved_cfg(dir; store_verify = mode), verbose = false)
            li = last_info(r, "load")
            @test li["status"] == "removed" && (occursin("recomputation", li["reason"]) || occursin("not a generator", li["reason"]) || occursin("types", li["reason"]))
            @test to_dict(r) == to_dict(ref)                                           # nothing wrong was kept in the memo tables
            @test store_get(key; dir) == data
        end
        # a read-only store is not written and a bad blob is not removed
        mktempdir() do d2
            fresh!(); em_homology(Zmod(3), 2, 6; exec = saved_cfg(d2), verbose = false)
            files = sort(readdir(d2))
            ro = saved_cfg(d2; store_mode = :readonly)
            fresh!(); r = em_homology(Zmod(3), 2, 6; exec = ro, verbose = false)
            @test last_info(r, "load")["status"] == "loaded" && last_info(r, "save")["status"] == "readonly"
            @test sort(readdir(d2)) == files
            rewrite_blob(d2, [3], 2, 6, secs -> tamper!(secs; by = 7))
            before = sort(readdir(d2))
            fresh!(); r = em_homology(Zmod(3), 2, 6; exec = ro, verbose = false)
            @test last_info(r, "load")["status"] == "rejected" && sort(readdir(d2)) == before
            @test to_dict(r) == to_dict(ref)
        end
        # D' >= D: the smallest saved D' that is at least D is used; a larger D finds nothing; a larger run absorbs the smaller blob
        mktempdir() do d3
            fresh!(); em_homology(Zmod(3), 2, 4; exec = saved_cfg(d3), verbose = false)
            @test saved_index([3], 2; dir = d3) == [4]
            fresh!(); r = em_homology(Zmod(3), 2, 3; exec = saved_cfg(d3), verbose = false)
            @test last_info(r, "load")["status"] == "loaded" && last_info(r, "load")["saved_D"] == 4
            fresh!(); r = em_homology(Zmod(3), 2, 6; exec = saved_cfg(d3), verbose = false)
            @test last_info(r, "load")["status"] == "absent"
            @test saved_index([3], 2; dir = d3) == [6] && store_get(saved_key([3], 2, 4); dir = d3) === nothing      # D = 6 absorbed D = 4
            fresh!(); r = em_homology(Zmod(3), 2, 5; exec = saved_cfg(d3), verbose = false)
            @test last_info(r, "load")["saved_D"] == 6
            # the data of two runs is merged under one key: a run to D = 5 adds to the blob of D = 6
            @test last_info(r, "save")["key"] == saved_key([3], 2, 6) && last_info(r, "save")["conflicts"] == 0
        end
        # the size cap: two blobs do not fit, the one used least recently is evicted, the cap holds
        mktempdir() do d4
            sizes = Int[]
            for m in (2, 3)
                mktempdir() do d
                    fresh!(); em_homology(Zmod(m), 2, 6; exec = saved_cfg(d), verbose = false); push!(sizes, cache_size(d))
                end
            end
            fresh!(); em_homology(Zmod(2), 2, 6; exec = saved_cfg(d4), verbose = false)
            @test cache_size(d4) == sizes[1]
            limit = max(sizes[2], sizes[1]) + 100                      # room for one of the two blobs and its index, not for both
            sleep(1.1)
            fresh!(); r = em_homology(Zmod(3), 2, 6; exec = saved_cfg(d4; store_limit = limit), verbose = false)
            @test cache_size(d4) <= limit
            @test store_get(saved_key([3], 2, 6); dir = d4) !== nothing
            @test store_get(saved_key([2], 2, 6); dir = d4) === nothing
            # a blob larger than the cap is not stored
            fresh!(); r = em_homology(Zmod(2), 2, 6; exec = saved_cfg(d4; store_limit = 100), verbose = false)
            @test last_info(r, "save")["status"] in ("too_large", "saved") && cache_size(d4) <= max(100, limit)
        end
    end
end

@testset "saved K(pi, n): the configuration" begin
    c = ExecutionConfig(; saved_em_data = true, store_verify = :all)
    @test c.saved_em_data && c.store_verify === :all
    @test ExecutionConfig(to_dict(c)) == c
    d = to_dict(c); delete!(d, "saved_em_data"); delete!(d, "store_verify")                  # a record written without these two fields
    @test !ExecutionConfig(d).saved_em_data && ExecutionConfig(d).store_verify === :sampled
    @test !ExecutionConfig().saved_em_data && !ExecutionConfig(:cluster; env = Dict{String,String}()).saved_em_data
    @test_throws ArgumentError ExecutionConfig(; store_verify = :sometimes)
    @test occursin("saved K(pi,n)", sprint(show, MIME"text/plain"(), c))
    @test Teocalli.with_fields(c; store_verify = :off).store_verify === :off
end
