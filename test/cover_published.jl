# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: universal covers of published triangulations, transcribed from the papers below (not from library files) and checked against what the
# papers state (f-vectors, closed pseudomanifold, vertex links, homology) before they are used.
#   - A. Bjorner and F. H. Lutz, "Simplicial manifolds, bistellar flips and a 16-vertex triangulation of the Poincare homology 3-sphere", Experimental Mathematics 9(2) (2000) 273-289:
#     Theorem 5 (p. 283), the 90 facets of Sigma^3_16, f = (16, 106, 180, 90); and p. 284, the 31 triangles of a Z-acyclic noncontractible 2-complex on 10 vertices, f = (10, 40, 31), "with
#     the same fundamental group as the Poincare homology 3-sphere" (Bredon 1972, p. 57). The pi_1 of both is the binary icosahedral group, of order 120.
#   - D. W. Walkup, "The lower bound conjecture for 3- and 4-manifolds", Acta Math. 125 (1970) 75-107, Section 8: the 22 points of the centrally symmetric 4-polytope P_0 (eight with all
#     coordinates +-sqrt(3)/3 and the last 0, twelve (+-beta e_i, +-beta) with beta = sqrt(2)/2, and (0, 0, 0, +-1)), 80 simplicial facets, f(P_0) = (22, 102, 160, 80); K_0 = Bd P_0 modulo
#     x -> -x is the triangulation of RP^3 with 11 vertices and 51 edges of Theorem 3, f(K_0) = (11, 51, 80, 40). The facets here are computed from the paper's points, not transcribed.
using Test
using Teocalli
using Teocalli: universal_cover, face_counts, facet_space, space_homology, homotopy_groups, homotopy_group, AbelianGroup, ExecutionConfig
isdefined(@__MODULE__, :rp_facets) || include("cover_helpers.jl")

# Theorem 5 of Bjorner-Lutz: Sigma^3_16, five columns of 18 facets as printed
const SIGMA16_TEXT = """
1 2 4 9
1 2 4 15
1 2 6 14
1 2 6 15
1 2 9 14
1 3 4 12
1 3 4 15
1 3 7 10
1 3 7 12
1 3 10 15
1 4 9 12
1 5 6 13
1 5 6 14
1 5 8 11
1 5 8 13
1 5 11 14
1 6 13 15
1 7 8 10
1 7 8 11
1 7 11 12
1 8 10 13
1 9 11 12
1 9 11 14
1 10 13 15
2 3 5 10
2 3 5 11
2 3 7 10
2 3 7 13
2 3 11 13
2 4 9 13
2 4 11 13
2 4 11 15
2 5 8 11
2 5 8 12
2 5 10 12
2 6 10 12
2 6 10 14
2 6 12 15
2 7 9 13
2 7 9 14
2 7 10 14
2 8 11 15
2 8 12 15
3 4 5 14
3 4 5 15
3 4 12 14
3 5 10 15
3 5 11 14
3 7 12 13
3 11 13 14
3 12 13 14
4 5 6 7
4 5 6 14
4 5 7 15
4 6 7 11
4 6 10 11
4 6 10 14
4 7 11 15
4 8 9 12
4 8 9 13
4 8 10 13
4 8 10 14
4 8 12 14
4 10 11 13
5 6 7 13
5 7 9 13
5 7 9 15
5 8 9 12
5 8 9 13
5 9 10 12
5 9 10 15
6 7 11 12
6 7 12 13
6 10 11 12
6 12 13 15
7 8 10 14
7 8 11 15
7 8 14 15
7 9 14 15
8 12 14 15
9 10 11 12
9 10 11 16
9 10 15 16
9 11 14 16
9 14 15 16
10 11 13 16
10 13 15 16
11 13 14 16
12 13 14 15
13 14 15 16
"""

# p. 284: the 10-vertex Z-acyclic complex, five columns as printed
const TEN_VERTEX_TEXT = """
1 2 4
1 2 5
1 3 6
1 3 8
1 3 10
1 4 8
1 4 9
1 5 7
1 5 10
1 6 7
1 6 9
2 3 5
2 3 7
2 3 8
2 4 6
2 4 10
2 6 7
2 6 8
2 8 10
3 5 6
3 5 9
3 7 9
3 7 10
4 5 6
4 5 7
4 5 8
4 7 9
4 7 10
5 8 9
5 8 10
6 8 9
"""

parse_facets(text) = [parse.(Int, split(l)) for l in split(strip(text), '\n')]

# the vertices of the links, and for a closed 3-manifold the check that each vertex link is a connected closed surface with chi = 2 (a 2-sphere)
function links_are_spheres(facets)
    for v in sort(unique(reduce(vcat, facets)))
        tri = [filter(!=(v), f) for f in facets if v in f]
        edges = Dict{Vector{Int},Int}()
        for t in tri, (a, b) in ((t[1], t[2]), (t[1], t[3]), (t[2], t[3]))
            edges[sort([a, b])] = get(edges, sort([a, b]), 0) + 1
        end
        all(==(2), values(edges)) || return false
        verts = sort(unique(reduce(vcat, tri)))
        length(verts) - length(edges) + length(tri) == 2 || return false
        comp = Set([verts[1]]); grow = true                     # connected
        while grow
            grow = false
            for t in tri
                if !isempty(intersect(comp, t)) && !issubset(t, comp)
                    union!(comp, t); grow = true
                end
            end
        end
        length(comp) == length(verts) || return false
    end
    return true
end

# every codimension-1 face lies in exactly two facets (a closed pseudomanifold)
function closed_pseudomanifold(facets)
    cnt = Dict{Vector{Int},Int}()
    for f in facets, i in eachindex(f)
        g = f[[j for j in eachindex(f) if j != i]]
        cnt[g] = get(cnt, g, 0) + 1
    end
    return all(==(2), values(cnt))
end

degree(facets, v) = length(unique(vcat((filter(!=(v), f) for f in facets if v in f)...)))

# Walkup's polytope P_0 (the 22 points), its boundary facets by brute force (the 4-subsets whose hyperplane supports all the points), and K_0 = Bd P_0 / (x -> -x)
function walkup_points()
    a, b = sqrt(3) / 3, sqrt(2) / 2
    pts = Vector{Float64}[[0, 0, 0, 1], [0, 0, 0, -1]]
    for i in 1:3, s in (-1, 1), t in (-1, 1)
        v = zeros(4); v[i] = s * b; v[4] = t * b; push!(pts, v)
    end
    for x in (-1, 1), y in (-1, 1), z in (-1, 1)
        push!(pts, [x * a, y * a, z * a, 0.0])
    end
    return pts
end

# the solution of M x = (1, 1, 1, 1) by elimination with partial pivoting, or nothing if M is singular (|pivot| < 1e-9)
function solve_ones(M::Matrix{Float64})
    A = hcat(M, ones(4))
    for c in 1:4
        p = argmax(abs.(A[c:4, c])) + c - 1
        abs(A[p, c]) < 1e-9 && return nothing
        A[c, :], A[p, :] = A[p, :], A[c, :]
        A[c, :] ./= A[c, c]
        for r in 1:4
            r != c && (A[r, :] .-= A[r, c] .* A[c, :])
        end
    end
    return A[:, 5]
end

function walkup_polytope()
    pts = walkup_points()
    n = length(pts)
    facets = Vector{Int}[]
    for a in 1:n, b in a + 1:n, c in b + 1:n, d in c + 1:n
        M = Float64[pts[i][k] for i in (a, b, c, d), k in 1:4]
        nrm = solve_ones(M)
        nrm === nothing && continue
        vals = [sum(nrm .* p) for p in pts]
        maximum(vals) > 1 + 1e-9 && continue
        count(v -> abs(v - 1) < 1e-9, vals) == 4 || error("a facet of P_0 that is not simplicial")
        push!(facets, [a, b, c, d])
    end
    anti = [findfirst(q -> all(abs.(q .+ p) .< 1e-9), pts) for p in pts]
    return pts, facets, anti
end

@testset "universal covers of published triangulations" begin
    @testset "Bjorner-Lutz, Theorem 5: the 16-vertex Poincare homology sphere" begin
        S = parse_facets(SIGMA16_TEXT)
        @test length(S) == 90 && all(f -> issorted(f) && length(unique(f)) == 4, S) && length(unique(S)) == 90
        @test face_counts(S) == [16, 106, 180, 90]                                              # the paper's f-vector
        @test closed_pseudomanifold(S) && links_are_spheres(S)                                   # a combinatorial 3-manifold
        # p. 284: the links of {3, 6}, of {10, 13, 14} and of {2, 4, 5, 7, 12} are pairwise combinatorially equivalent, so they have equal numbers of vertices
        @test degree(S, 3) == degree(S, 6) && degree(S, 10) == degree(S, 13) == degree(S, 14) && length(unique(degree(S, v) for v in (2, 4, 5, 7, 12))) == 1
        @test homology_of(S, 3) == [Z1, Z0, Z0, Z1]                                              # a homology 3-sphere
        U = universal_cover(S)
        @test U.status === :finite && U.order == 120                                             # the binary icosahedral group
        @test U.table_certificate.ok && U.table_certificate.regular === true && U.lift_certificate.ok && U.gate.outcome === :trivial && U.deck_ok === true
        @test face_counts(U.cover_facets) == 120 .* face_counts(S) && chi(U.cover_facets) == 0
        @test Teocalli.deck_action_check(U).checked == false                                      # 120 x 376 simplices: over max_simplices
    end

    @testset "Bjorner-Lutz p. 284: the 10-vertex Z-acyclic complex with the fundamental group of the Poincare sphere" begin
        T = parse_facets(TEN_VERTEX_TEXT)
        @test length(T) == 31 && all(f -> issorted(f) && length(unique(f)) == 3, T) && length(unique(T)) == 31
        @test face_counts(T) == [10, 40, 31]                                                     # the paper's f-vector
        @test homology_of(T, 2) == [Z1, Z0, Z0]                                                  # Z-acyclic
        U = universal_cover(T)
        @test U.status === :finite && U.order == 120 && U.table_certificate.ok && U.lift_certificate.ok && U.gate.outcome === :trivial && U.deck_ok === true
        @test face_counts(U.cover_facets) == 120 .* [10, 40, 31] && chi(U.cover_facets) == 120   # chi(cover) = |G| chi(X)
    end

    @testset "Walkup: K_0 = Bd P_0 / (x -> -x), the 11-vertex RP^3" begin
        pts, P, anti = walkup_polytope()
        @test length(pts) == 22 && all(p -> abs(sum(abs2, p) - 1) < 1e-12, pts) && length(P) == 80          # on the unit sphere, 80 simplicial facets
        @test face_counts(P) == [22, 102, 160, 80]                                                # f(P_0) as in the paper
        @test all(i -> anti[anti[i]] == i && anti[i] != i, 1:22)
        # (8.1): no centrally symmetric pair of vertices is joined by a path of fewer than 3 edges, so the quotient is a simplicial complex
        adj = Dict(v => Set{Int}() for v in 1:22)
        for f in P, a in f, b in f
            a != b && push!(adj[a], b)
        end
        @test all(v -> !(anti[v] in adj[v]) && isempty(intersect(adj[v], adj[anti[v]])), 1:22)
        reps = sort(unique(min(v, anti[v]) for v in 1:22)); ren = Dict(v => i for (i, v) in enumerate(reps))
        K = sort(unique([sort([ren[min(v, anti[v])] for v in f]) for f in P]))
        @test length(K) == 40 && all(f -> length(unique(f)) == 4, K) && face_counts(K) == [11, 51, 80, 40]      # Theorem 3: 11 vertices and 51 edges
        @test closed_pseudomanifold(K) && links_are_spheres(K)
        @test homology_of(K, 3) == [Z1, AbelianGroup(0, [2]), Z0, Z1]                              # H_*(RP^3)
        U = universal_cover(K)
        @test U.status === :finite && U.order == 2 && U.table_certificate.ok && U.lift_certificate.ok && U.gate.outcome === :trivial && U.deck_ok === true
        @test face_counts(U.cover_facets) == face_counts(P) && length(U.cover_facets) == 80       # the cover has the f-vector of Bd P_0, a 3-sphere
        @test Teocalli.deck_action_check(U).ok
        @test [homotopy_group(homotopy_groups(K, 4; verbose = false), k) for k in 2:4] == [Z0, Z1, AbelianGroup(0, [2])]      # pi_k(RP^3) = pi_k(S^3)
    end

    @testset "RP^2 with 6 vertices (the hemi-icosahedron): its cover is the icosahedron" begin
        rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]
        @test face_counts(rp2) == [6, 15, 10] && closed_pseudomanifold(rp2)
        U = universal_cover(rp2)
        @test U.status === :finite && U.order == 2 && U.gate.outcome === :trivial && U.deck_ok === true
        @test face_counts(U.cover_facets) == [12, 30, 20] && all(v -> degree(U.cover_facets, v) == 5, 1:12)            # the icosahedron: 12 vertices of degree 5, 30 edges, 20 triangles
        @test homology_of(U.cover_facets, 2) == [Z1, Z0, Z1] && Teocalli.deck_action_check(U).ok
        @test [homotopy_group(homotopy_groups(rp2, 4; verbose = false), k) for k in 2:4] == [Z1, Z1, AbelianGroup(0, [2])]
    end
end
