# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests for Teocalli.Pi1 and AbelianGroups. Small textbook complexes only; the canonical inputs are never read here
# (a separate comparison against Sage does that).
using Test
using JSON
using Teocalli
using Teocalli: AbelianGroup, abelian_group_from_relations
const Pi1 = Teocalli.Pi1

# a facet list is a closed surface when every edge lies in exactly 2 triangles; chi = V - E + F
function surface_chi(facets)
    all(f -> length(f) == 3, facets) || return nothing
    count = Dict{Tuple{Int,Int},Int}()
    for f in facets, (a, b) in ((f[1], f[2]), (f[1], f[3]), (f[2], f[3]))
        e = (min(a, b), max(a, b)); count[e] = get(count, e, 0) + 1
    end
    all(==(2), values(count)) || return nothing
    return length(unique(vcat(facets...))) - length(count) + length(facets)
end

# the permutation of 1..n with the given disjoint cycles
function cycles(n, cs...)
    p = collect(1:n)
    for c in cs, i in eachindex(c)
        p[c[i]] = c[mod1(i + 1, length(c))]
    end
    return p
end

const S2 = [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]
const RP2 = [[1, 2, 3], [1, 3, 4], [1, 4, 5], [1, 5, 6], [1, 6, 2], [2, 3, 5], [3, 4, 6], [4, 5, 2], [5, 6, 3], [6, 2, 4]]
const TORUS = vcat([sort([mod(i, 7) + 1, mod(i + 1, 7) + 1, mod(i + 3, 7) + 1]) for i in 0:6],
                   [sort([mod(i, 7) + 1, mod(i + 2, 7) + 1, mod(i + 3, 7) + 1]) for i in 0:6])

# the triangle group <x, y | x^p, y^q, (xy)^r> as a presentation
triangle_group(p, q, r) = Pi1.Presentation(2, [repeat(Int32[1], p), repeat(Int32[2], q), repeat(Int32[1, 2], r)])

@testset "pi1" begin
    @testset "test data are closed surfaces with the right Euler characteristic" begin
        @test surface_chi(S2) == 2
        @test surface_chi(RP2) == 1
        @test surface_chi(TORUS) == 0
        @test length(TORUS) == 14
    end

    @testset "AbelianGroup, Smith form" begin
        @test abelian_group_from_relations([2 4; 6 8], 2) == AbelianGroup(0, [2, 4])      # det -8, gcd of entries 2
        @test abelian_group_from_relations(zeros(Int, 0, 3), 3) == AbelianGroup(3, Int[])
        @test abelian_group_from_relations([1 0; 0 1], 2) == AbelianGroup(0, Int[])
        @test abelian_group_from_relations([2 0 0; 0 0 0], 3) == AbelianGroup(2, [2])
        @test iszero(AbelianGroup(0, Int[])) && !iszero(AbelianGroup(0, [2]))
        @test_throws ArgumentError AbelianGroup(0, [1])
        @test_throws ArgumentError AbelianGroup(0, [3, 2])
        @test_throws ArgumentError AbelianGroup(0, [2, 3])
        # overflow is an error, never a wraparound: the Smith form of this matrix has the entry det = -(2^126 + 1)
        @test_throws OverflowError abelian_group_from_relations([typemax(Int) 1; 1 -typemax(Int)], 2)
        @test sprint(show, AbelianGroup(2, [2, 4])) == "Z^2 + Z/2 + Z/4"
        @test Teocalli.direct_sum([AbelianGroup(1, [2]), AbelianGroup(0, [3]), AbelianGroup(0, Int[])]) == AbelianGroup(1, [6])
        @test Teocalli.direct_sum(AbelianGroup[]) == AbelianGroup(0, Int[])
    end

    @testset "words" begin
        @test Pi1.freely_reduce(Int32[1, 2, -2, -1, 3]) == Int32[3]
        @test Pi1.cyclically_reduce(Int32[1, 2, 3, -1]) == Int32[2, 3]
        @test Pi1.cyclically_reduce(Int32[1, -1]) == Int32[]
        @test Pi1.inverse(Int32[1, -2, 3]) == Int32[-3, 2, -1]
        # equal up to rotation and inversion
        @test Pi1.canonical(Int32[2, 1, 3]) == Pi1.canonical(Int32[1, 3, 2])
        @test Pi1.canonical(Int32[-3, -1, -2]) == Pi1.canonical(Int32[2, 1, 3])
        @test Pi1.canonical(Int32[-1]) == Pi1.canonical(Int32[1])
        P = Pi1.Presentation(2, [Int32[1, 2], Int32[2, 1], Int32[-2, -1], Int32[1, -1]])
        @test length(P.relators) == 1
    end

    @testset "Tietze on hand presentations" begin
        # <a, b | a b, a> is trivial
        P = Pi1.Presentation(2, [Int32[1, 2], Int32[1]])
        moves, stack = Pi1.simplify!(P)
        @test Pi1.nalive(P) == 0 && isempty(P.relators)
        P0 = Pi1.Presentation(2, [Int32[1, 2], Int32[1]])
        R = Pi1.replay_moves(P0, moves)
        @test Pi1.nalive(R) == 0 && isempty(R.relators)
        # <x, y | x y x^-1 y^-2, x> is trivial
        P = Pi1.Presentation(2, [Int32[1, 2, -1, -2, -2], Int32[1]])
        Pi1.simplify!(P)
        @test Pi1.nalive(P) == 0
        # <a, b, c | a b, b c, a c a> is Z/3
        P = Pi1.Presentation(3, [Int32[1, 2], Int32[2, 3], Int32[1, 3, 1]])
        Pi1.simplify!(P)
        @test Pi1.nalive(P) == 1
        @test Pi1.abelianization(P) == AbelianGroup(0, [3])
        # a presentation with no generator occurring once in a relator is left alone
        P = Pi1.Presentation(2, [Int32[1, 1, 2, 2], Int32[1, 2, 1, 2, 2]])
        moves, _ = Pi1.simplify!(P)
        @test isempty(moves) && Pi1.nalive(P) == 2
        # the occurs-once precondition of every move is checked on replay
        P0 = Pi1.Presentation(2, [Int32[1, 2], Int32[1]])
        @test_throws Pi1.TietzeError Pi1.replay_moves(P0, [(2, 2)])      # 2 does not occur in relator 2
        @test_throws Pi1.TietzeError Pi1.replay_moves(P0, [(1, 5)])      # no relator 5
        @test_throws Pi1.TietzeError Pi1.replay_moves(P0, [(1, 1), (1, 1)])      # generator 1 is dead
        P1 = Pi1.Presentation(1, [Int32[1, 1]])
        @test_throws Pi1.TietzeError Pi1.replay_moves(P1, [(1, 1)])      # x occurs twice
        P2 = Pi1.Presentation(2, [Int32[1, 2, 1, 2, 2]])                # a occurs twice, b three times
        @test_throws Pi1.TietzeError Pi1.eliminate!(P2, 1, 1)
        @test_throws Pi1.TietzeError Pi1.eliminate!(P2, 2, 1)
        @test_throws Pi1.TietzeError Pi1.eliminate!(Pi1.Presentation(2, [Int32[1]]), 2, 1)      # b occurs 0 times
    end

    @testset "finite groups" begin
        G5, SL, PSL, G7 = Pi1.A5(), Pi1.SL25(), Pi1.PSL27(), Pi1.A7()
        @test length.((G5, SL, PSL, G7)) == (60, 120, 168, 2520)
        @test length.(getfield.((G5, SL, PSL, G7), :class_reps)) == (5, 9, 6, 9)      # numbers of conjugacy classes
        for G in (G5, SL, PSL, G7)
            @test G.class_reps[end] == G.identity == 1                              # the trivial class is last
            @test all(a -> Pi1.perm_mul(G.elements[a], G.inverses[a]) == collect(1:G.degree), 1:min(length(G), 200))
        end
        @test Pi1.perm_mul([2, 3, 1], [1, 3, 2]) == [3, 2, 1]                      # apply a, then b
    end

    # the binary icosahedral group <s, t | (st)^2 = s^3 = t^5>: pi_1 of the Poincare sphere, order 120 = SL(2,5)
    @testset "Poincare sphere group, presentation level" begin
        rels = [Int32[1, 2, 1, 2, -1, -1, -1], Int32[1, 1, 1, -2, -2, -2, -2, -2]]
        P = Pi1.Presentation(2, rels)
        @test Pi1.abelianization(P) == AbelianGroup(0, Int[])
        c = Pi1.Component(Int[], Tuple{Int,Int}[], P)
        r = Pi1.gate_component(c, 1)
        @test r.outcome == :nontrivial && r.kind == "perm" && r.method == "A5"
        @test length(r.images) == 2 && all(p -> length(p) == 5, r.images)
        Pi1.check_representation(P, r.images; context = "test")
        # nontrivial homomorphisms: to A5, SL(2,5) and A7 (A5 < A7), none to PSL(2,7) (it has no subgroup of order 60 or 120)
        @test Pi1.find_nontrivial_hom(P, Pi1.A5())[1] == :found
        status, img = Pi1.find_nontrivial_hom(P, Pi1.SL25())
        @test status == :found
        G = Pi1.SL25(); cur = zeros(Int, G.degree)
        imgv = [img[1], img[2]]
        @test all(r -> Pi1.is_identity_perm(Pi1.eval_in_group!(cur, G, r, imgv)), rels)
        @test any(x -> imgv[x] != G.identity, 1:2)
        @test Pi1.find_nontrivial_hom(P, Pi1.PSL27())[1] == :none
        @test Pi1.find_nontrivial_hom(P, Pi1.A7())[1] == :found
        # a node budget of 1 ends the search with :budget, not :none
        @test Pi1.find_nontrivial_hom(P, Pi1.A5(); budget = Pi1.Budget(nodes = 1))[1] == :budget
        # wrong images are rejected
        a, b = r.images
        e5 = collect(1:5)
        @test_throws ErrorException Pi1.check_representation(P, [a, a]; context = "x")         # relators fail
        @test_throws ErrorException Pi1.check_representation(P, [a, [1, 1, 3, 4, 5]]; context = "x")      # not a permutation
        @test_throws ErrorException Pi1.check_representation(P, [a, [2, 1]]; context = "x")             # degrees differ
        @test_throws ErrorException Pi1.check_representation(P, [e5, e5]; context = "x")               # trivial homomorphism
        @test_throws ErrorException Pi1.check_representation(P, [a]; context = "x")                    # one image missing
        @test_throws ErrorException Pi1.check_representation(P, [a, [2, 1, 3, 4, 5]]; context = "x")   # b changed
        # the group is perfect and has no generators to spare: a presentation without generators has no nontrivial image
        @test_throws ErrorException Pi1.check_representation(Pi1.Presentation(0, Pi1.Word[]), Vector{Int}[]; context = "x")
    end

    # triangle groups Delta(p, q, r) = <x, y | x^p, y^q, (xy)^r>: the three Brieskorn spheres Sigma(p,5,7) that no group up to
    # PSL(2,7) can see map onto Delta(p,5,7), which maps onto A7 (images given by the user, checked here, not assumed)
    @testset "triangle groups (p,5,7) map to A7" begin
        y = cycles(7, [1, 2, 3, 4, 5])
        for (p, x) in ((2, cycles(7, [1, 6], [2, 7])), (3, cycles(7, [1, 6, 7])), (4, cycles(7, [1, 6], [2, 7])))
            P = triangle_group(p, 5, 7)
            @test Pi1.abelianization(P) == AbelianGroup(0, Int[])                       # perfect
            Pi1.check_representation(P, [x, y]; context = "(p,5,7)")                    # the given images work
            r = Pi1.gate_component(Pi1.Component(Int[], Tuple{Int,Int}[], P), 1)
            @test r.outcome == :nontrivial && r.kind == "perm" && r.method == "A7"
            @test r.searched == ["A5:none", "SL25:none", "PSL27:none"]
            Pi1.check_representation(P, r.images; context = "found")
            @test all(q -> length(q) == 7, r.images)
        end
        # a node budget makes the search end with :budget, which leaves the entry unknown
        r = Pi1.gate_component(Pi1.Component(Int[], Tuple{Int,Int}[], triangle_group(2, 5, 7)), 1;
                               budget = Pi1.Budget(nodes = 3))
        @test r.outcome == :unknown && all(endswith(":budget"), r.searched)
        # Delta(2,3,5) has A5 as a quotient: the search stops at the first group that works
        r = Pi1.gate_component(Pi1.Component(Int[], Tuple{Int,Int}[], triangle_group(2, 3, 5)), 1)
        @test r.method == "A5"
    end

    @testset "S^2: trivial with a replayable certificate" begin
        r = Pi1.pi1_gate(S2)
        @test r.outcome == :trivial
        c = only(r.components)
        @test c.kind == "tietze" && c.simplified.gens == 0 && c.original.gens == 3 && !isempty(c.moves)
        cert = Pi1.certificate_dict(r; facets_sha256 = "0"^64)
        text = JSON.json(cert)
        @test Pi1.verify_certificate(S2, text) == :trivial
        @test Pi1.verify_certificate(S2, cert; smith = true) == :trivial
        @test cert["construction"] == Pi1.EDGEPATH_CONSTRUCTION && cert["schema"] == Pi1.CERT_SCHEMA
        @test !occursin("vertices\":[", text)                                   # no facet or vertex data in the certificate
        # replay: the hash must match, a changed move must fail, a truncated list must not reach the empty presentation
        tamper(f) = (bad = JSON.parse(text; dicttype = Dict{String,Any}); f(bad); bad)
        @test_throws ErrorException Pi1.verify_certificate(S2, tamper(b -> b["components"][1]["moves"] = b["components"][1]["moves"][1:end - 1]))
        @test_throws ErrorException Pi1.verify_certificate(S2, tamper(b -> b["components"][1]["moves_sha256"] = "0"^64))
        @test_throws Pi1.TietzeError Pi1.verify_certificate(S2, tamper(b -> b["components"][1]["moves"][1] = [99, 1]))
        # the occurs-once precondition on replay: a first move naming a relator where x does not occur exactly once
        P0 = only(Pi1.edge_path_presentations(S2)).presentation
        x0, i0 = c.moves[1]
        bad_i = findfirst(i -> count(g -> abs(g) == x0, P0.relators[i]) != 1, eachindex(P0.relators))
        @test bad_i !== nothing
        @test_throws Pi1.TietzeError Pi1.verify_certificate(S2, tamper(b -> b["components"][1]["moves"][1] = [x0, bad_i]))
        # the certificate is bound to the construction and to the presentation it was made for
        @test_throws ErrorException Pi1.verify_certificate(S2, tamper(b -> b["construction"] = "teocalli-edge-path/0"))
        @test_throws ErrorException Pi1.verify_certificate(S2, tamper(b -> b["components"][1]["presentation_sha256"] = "0"^64))
        @test_throws ErrorException Pi1.verify_certificate(S2, tamper(b -> b["schema"] = "teocalli-pi1/0"))
        @test_throws ErrorException Pi1.verify_certificate(TORUS, cert)         # another complex: the presentation differs
        # the same complex with its facets in another order gives the same presentation, so the certificate still replays
        @test Pi1.verify_certificate(reverse(S2), cert) == :trivial
    end

    @testset "RP^2: nontrivial by a character to Z/2" begin
        r = Pi1.pi1_gate(RP2)
        @test r.outcome == :nontrivial
        c = only(r.components)
        @test c.kind == "perm" && c.method == "character Z/2" && c.abelianization == AbelianGroup(0, [2])
        @test length(c.images) == 10 && all(p -> p in ([1, 2], [2, 1]), c.images) && any(p -> p == [2, 1], c.images)
        good = JSON.json(Pi1.certificate_dict(r))
        @test Pi1.verify_certificate(RP2, good) == :nontrivial
        @test Pi1.verify_certificate(RP2, good; smith = true) == :nontrivial
        # images are checked on the ORIGINAL relators: flipping any one breaks a triangle relator (each edge lies in two triangles
        # and appears there once, so its exponent sum is odd)
        for i in 1:10
            bad = JSON.parse(good; dicttype = Dict{String,Any})
            im = bad["components"][1]["images"]; im[i] = im[i] == [1, 2] ? [2, 1] : [1, 2]
            @test_throws ErrorException Pi1.verify_certificate(RP2, bad)
        end
        bad = JSON.parse(good; dicttype = Dict{String,Any}); bad["components"][1]["images"] = [[1, 2] for _ in 1:10]
        @test_throws ErrorException Pi1.verify_certificate(RP2, bad)                        # trivial homomorphism
        bad = JSON.parse(good; dicttype = Dict{String,Any}); bad["components"][1]["abelianization"] = Dict("free_rank" => 0, "torsion" => [3])
        @test_throws ErrorException Pi1.verify_certificate(RP2, bad; smith = true)
    end

    @testset "torus: nontrivial, abelianization Z^2" begin
        r = Pi1.pi1_gate(TORUS)
        @test r.outcome == :nontrivial
        c = only(r.components)
        @test c.kind == "perm" && c.method == "character Z/2" && c.abelianization == AbelianGroup(2, Int[])
        @test Pi1.verify_certificate(TORUS, JSON.json(Pi1.certificate_dict(r)); smith = true) == :nontrivial
        # the presentation before simplification already has the same abelianization
        @test Pi1.abelianization(only(Pi1.edge_path_presentations(TORUS)).presentation) == AbelianGroup(2, Int[])
    end

    @testset "characters mod p as permutations" begin
        # <x | x^6>: p = 2 (smallest prime of the first invariant factor), the image of x is the swap
        P = Pi1.Presentation(1, [Int32[1, 1, 1, 1, 1, 1]])
        ab = Pi1.abelianization(P)
        @test ab == AbelianGroup(0, [6])
        p, res = Pi1.abelian_character(P, P, Tuple{Int,Pi1.Word}[], ab)
        @test p == 2 && res == [1]
        Pi1.check_representation(P, [Pi1.rotation_perm(1, 3)]; context = "x")       # 6 = 0 mod 3 as well
        @test_throws ErrorException Pi1.check_representation(Pi1.Presentation(1, [Int32[1, 1, 1]]), [Pi1.rotation_perm(1, 2)];
                                                             context = "x")           # x^3 is the swap in S_2
        # <a, b | b a^-2, a^4>: b is eliminated, its value comes from the stack
        P0 = Pi1.Presentation(2, [Int32[2, -1, -1], Int32[1, 1, 1, 1]])
        P = copy(P0); _, stack = Pi1.simplify!(P)
        ab = Pi1.abelianization(P)
        p, res = Pi1.abelian_character(P0, P, stack, ab)
        Pi1.check_representation(P0, [Pi1.rotation_perm(r, p) for r in res]; context = "x")
        @test Pi1.nullvector_mod([1 1; 1 1], 2) !== nothing
        @test Pi1.nullvector_mod([1 0; 0 1], 2) === nothing
    end

    @testset "degenerate complexes" begin
        pt = Pi1.pi1_gate([[1]])
        @test pt.outcome == :trivial && only(pt.components).original.gens == 0
        two = Pi1.pi1_gate([[1], [2]])                                       # S^0: two components, each trivial
        @test two.outcome == :trivial && length(two.components) == 2
        @test Pi1.verify_certificate([[1], [2]], JSON.json(Pi1.certificate_dict(two))) == :trivial
        # a circle (triangle boundary) and a point: one component is nontrivial, so the entry is
        mixed = Pi1.pi1_gate([[1, 2], [2, 3], [1, 3], [7]])
        @test mixed.outcome == :nontrivial && length(mixed.components) == 2
        @test [c.outcome for c in mixed.components] == [:nontrivial, :trivial]
        @test mixed.components[1].abelianization == AbelianGroup(1, Int[])
        @test Pi1.entry_abelianization(mixed) == AbelianGroup(1, Int[])
        @test Pi1.verify_certificate([[1, 2], [2, 3], [1, 3], [7]], JSON.json(Pi1.certificate_dict(mixed))) == :nontrivial
        # a solid triangle is contractible
        @test Pi1.pi1_gate([[1, 2, 3]]).outcome == :trivial
        @test Pi1.pi1_gate([[1, 2, 3, 4]]).outcome == :trivial
        @test_throws ArgumentError Pi1.edge_path_presentations([Int[]])
    end

    @testset "the edge-path presentation is deterministic and hashed" begin
        a = Pi1.edge_path_presentations(RP2)[1].presentation
        b = Pi1.edge_path_presentations(reverse(RP2))[1].presentation
        @test a.relators == b.relators && a.ngens == b.ngens == 10      # 15 edges - 5 tree edges
        @test Pi1.presentation_sha256(a) == Pi1.presentation_sha256(b)
        @test Pi1.presentation_sha256(a) != Pi1.presentation_sha256(Pi1.edge_path_presentations(TORUS)[1].presentation)
        @test length(Pi1.presentation_sha256(a)) == 64
        @test startswith(Pi1.EDGEPATH_CONSTRUCTION, "teocalli-edge-path/1")
    end
end
