# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the towers on universal covers against the known groups: RP^3 and lens spaces against S^3 (pi_2..pi_5), the cover route against the wedge of 2-spheres on
# presentation complexes (r = 1 and r = 4), and the same canonical form for 1 and 4 workers. Constructed complexes: test/cover_helpers.jl.
using Test
using Teocalli
using Teocalli: homotopy_groups, homotopy_group, sphere, to_dict, canonical_json, AbelianGroup, ExecutionConfig
isdefined(@__MODULE__, :rp_facets) || include("cover_helpers.jl")

@testset "towers on universal covers against the known groups" begin
    groups(r, ks) = [homotopy_group(r, k) for k in ks]
        # RP^3 and the lenses against S^3: pi_2 = 0, pi_3 = Z, pi_4 = pi_5 = Z/2 (the order of the cover is the order of pi_1; the groups are those of S^3)
        s3 = groups(homotopy_groups(sphere(3), 5; verbose = false), 2:5)
        @test s3 == [Z0, Z1, AbelianGroup(0, [2]), AbelianGroup(0, [2])]
        @test groups(homotopy_groups(rp_facets(3), 5; verbose = false), 2:5) == s3
        @test groups(homotopy_groups(lens_facets(3, 1), 5; verbose = false), 2:5) == s3
        @test groups(homotopy_groups(lens_facets(5, 2), 5; verbose = false), 2:5) == s3
        # the cover route and the wedge route agree on 2-complexes with r = |pi_1| chi - 1 up to 4: Z/2 (r = 1), Z/3 (r = 2), Z/5 (r = 4)
        for (rels, N, r) in [([[1, 1]], 2, 1), ([[1, 1, 1, 1, 1]], 5, 4)]
            fs = presentation_facets(rels)
            a = homotopy_groups(fs, 3; verbose = false); b = homotopy_groups(fs, 3; verbose = false, via = :wedge)
            @test groups(a, 2:3) == groups(b, 2:3) == [AbelianGroup(r, Int[]), AbelianGroup(r + r * (r - 1) ÷ 2, Int[])] && b.method["wedge_rank"] == r && a.method["cover"]["order"] == N
        end
        # the result does not depend on the number of workers
        j(w) = canonical_json(to_dict(homotopy_groups(rp_facets(2), 3; verbose = false, exec = ExecutionConfig(workers = w))))
        @test j(1) == j(4)
end
