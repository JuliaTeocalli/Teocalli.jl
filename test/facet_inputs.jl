# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: spaces from facet lists, facet files and files in Lutz's format. The files are written here from generated complexes
# (the boundary of a simplex, Mobius's 7-vertex torus); no data of Lutz's library is used.
using Test
using Teocalli
using Teocalli: facet_space, read_lutz, parse_lutz, lutz_spaces, space_homology, pi1_status, homotopy_groups, AbelianGroup, Space

const Zf = AbelianGroup(1, Int[]); const Of = AbelianGroup(0, Int[])
boundary_simplex(n) = [deleteat!(collect(1:n + 2), i) for i in 1:n + 2]               # the boundary of the (n+1)-simplex: S^n
torus7() = vcat([sort([i, mod1(i + 1, 7), mod1(i + 3, 7)]) for i in 1:7], [sort([i, mod1(i + 2, 7), mod1(i + 3, 7)]) for i in 1:7])
lutz_text(name, fs; wrap = 0) = name * "=[" * join([(wrap > 0 && k > 1 && (k - 1) % wrap == 0 ? "\n  " : "") * "[" * join(f, ",") * "]" for (k, f) in enumerate(fs)], ",") * "]"

@time @testset "facet inputs" begin
    @testset "facet lists and files" begin
        S = facet_space(boundary_simplex(3); name = "dD4")
        @test S isa Space && space_homology(S, 4) == [Zf, Of, Of, Zf, Of] && pi1_status(S) === :trivial
        @test S.facets == sort(boundary_simplex(3)) && S.model === :contractible
        T = facet_space(torus7(); name = "T7")
        @test space_homology(T, 3) == [Zf, AbelianGroup(2, Int[]), Zf, Of] && pi1_status(T) === :nontrivial
        mktempdir() do dir
            p = joinpath(dir, "dD4.txt")
            write(p, join((join(f, ",") for f in boundary_simplex(3)), "\n") * "\n")
            F = facet_space(p)
            @test F.name == "dD4" && F.facets_sha256 !== nothing && space_homology(F, 4) == space_homology(S, 4)
        end
        @test_throws ArgumentError facet_space(Vector{Int}[])
    end

    @testset "Lutz's format" begin
        text = lutz_text("sphere_3_5", boundary_simplex(3)) * "\n" * lutz_text("torus_2_7", torus7(); wrap = 4) * "\n"
        cs = parse_lutz(text)
        @test [first(c) for c in cs] == ["sphere_3_5", "torus_2_7"]
        @test last(cs[1]) == boundary_simplex(3) && last(cs[2]) == torus7()
        # whitespace anywhere, a block without a name
        @test parse_lutz(" [ [1, 2,3] ,\n [1,2, 4],[1,3,4],\n[2,3,4] ]\n"; source = "/x/tet.lex") == ["tet_1" => [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]]
        mktempdir() do dir
            p = joinpath(dir, "two.lex")
            write(p, text)
            @test read_lutz(p) == cs
            Ss = lutz_spaces(p)
            @test [S.name for S in Ss] == ["sphere_3_5", "torus_2_7"]
            @test space_homology(Ss[1], 3) == [Zf, Of, Of, Zf] && space_homology(Ss[2], 2) == [Zf, AbelianGroup(2, Int[]), Zf]
        end
        # malformed input: the error names the line
        for (bad, what) in [("a=[[1,2,3],[1,2]\n", "ends"), ("a=[[1,2,3]\n[1,2,4]]", "expected"), ("a=[[1,x,3]]", "vertex label"), ("a=[[0,1]]", "positive"),
                            ("a=[]", "no facet"), ("a=[[1,2]]\na=[[1,3]]", "twice"), ("a=[[1,1]]", "repeats"), ("just text\n", "block"), ("", "no complex"),
                            ("a=[[1,2],\n[2,3],\n[3;4]]", "line 3")]
            e = try parse_lutz(bad); nothing catch err; err end
            @test e isa ArgumentError && occursin(what, e.msg)
        end
    end
end
