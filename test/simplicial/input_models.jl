# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the input models raw / reduce / contractible.
using Test
using Teocalli
using Teocalli: AbelianGroup, contractible_greedy, greedy_enlarge, pystr, maximal_faces, components, all_faces, closure_of, spanning_completion!, Subcomplex,
    input_model, quotient_model, quotient_map, nondegenerate_counts, simplicial_set_chain_complex, simplicial_set_failures, check_simplicial_set, simplicial_chain_complex,
    homology_group, f_vector, simplicial_morphism_chain_map, cone, check_dd, generator_count

V(x) = Vector{Int32}[Int32.(f) for f in x]
im_subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in im_subsets(v - 1, k - 1)]
im_sphere(d) = [collect(s) for s in im_subsets(d + 2, d + 1)]
im_torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(im_torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
im_rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]

const MODEL_FIXTURES = [("S2", im_sphere(2)), ("S3", im_sphere(3)), ("rp2", im_rp2), ("torus7", im_torus7),
                        ("wedge", [[1, 2], [2, 3], [1, 3], [1, 4], [4, 5], [1, 5]]), ("two components", [[1, 2], [2, 3], [1, 3], [4, 5], [5, 6], [4, 6], [7]]),
                        ("pendant triangle", [[1, 2], [1, 3], [2, 3, 4]]), ("point", [[1]]), ("simplex", [[1, 2, 3, 4]]),
                        ("square", [[1, 2], [2, 3], [3, 4], [1, 4]]), ("sphere 0 labels", [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]])]

@testset "input models" begin
    @testset "Sage's greedy" begin
        # Sage's docstring: the 2-sphere as the boundary of the 3-simplex, _contractible_subcomplex() has facets {012, 013, 023}
        @test Set(contractible_greedy(V(im_sphere(2) .|> f -> f .- 1))) == Set(V([[0, 1, 2], [0, 1, 3], [0, 2, 3]]))
        # the order of str: "(0, 1, 10)" < "(0, 10, 11)" < "(1, 2)", and a 1-tuple is "(5,)"
        @test pystr([0, 1, 10]) < pystr([0, 10, 11]) < pystr([1, 2]) && pystr([5]) == "(5,)" && pystr([0, 10]) == "(0, 10)"
        # a triangle boundary: the two first edges join, the third meets L in two points
        @test contractible_greedy(V([[1, 2], [1, 3], [2, 3]])) == V([[1, 2], [1, 3]])
        # a full simplex and a path are contractible, so absorbed whole
        @test Set(contractible_greedy(V([[1, 2, 3, 4]]))) == Set(V([[1, 2, 3, 4]]))
        @test Set(contractible_greedy(V([[1, 2], [2, 3], [3, 4]]))) == Set(V([[1, 2], [2, 3], [3, 4]]))
        @test maximal_faces(V([[1], [1, 2], [2], [2, 3], []])) == V([[1, 2], [2, 3]]) || Set(maximal_faces(V([[1], [1, 2], [2], [2, 3]]))) == Set(V([[1, 2], [2, 3]]))
        @test length(components(V([[1, 2], [2, 3], [4, 5], [6]]))) == 3
    end

    @testset "spanning completion" begin
        L = closure_of(V([[1]]))
        spanning_completion!(L, V([[1, 2], [2, 3], [3, 4], [1, 4]]))
        @test L.verts == Set(Int32.([1, 2, 3, 4])) && length(L.faces) == 4 + 3        # a path: 4 vertices, 3 edges
        # K = [[1,2],[1,3],[2,3,4]]: Sage's greedy leaves vertex 4 out of L, the completion adds an edge to it
        K = V([[1, 2], [1, 3], [2, 3, 4]])
        @test contractible_greedy(K) == V([[1, 2], [1, 3]])
        X = input_model(K, :contractible)
        @test nondegenerate_counts(X) == [1, 2, 1]
        @test [homology_group(simplicial_set_chain_complex(X), n) for n in 0:2] == [AbelianGroup(1, Int[]), AbelianGroup(1, Int[]), AbelianGroup(0, Int[])]
    end

    @testset "models of the fixtures" begin
        for (name, K) in MODEL_FIXTURES
            Kv = V([sort(f) for f in K])
            dim = maximum(length, K) - 1
            Cref = simplicial_chain_complex(K)
            ncomp = length(components(Kv))
            counts = Dict{Symbol,Vector{Int}}()
            raw = input_model(Kv, :raw)
            Craw = simplicial_set_chain_complex(raw)
            for kind in (:raw, :reduce, :contractible)
                X = kind === :raw ? raw : input_model(Kv, kind)
                C = simplicial_set_chain_complex(X)
                @test check_simplicial_set(X, dim + 1)
                @test check_dd(C, dim + 1)
                @test [homology_group(C, n) for n in 0:dim] == [homology_group(Cref, n) for n in 0:dim]
                counts[kind] = nondegenerate_counts(X)
                kind === :raw || @test counts[kind][1] == ncomp
                # the quotient map is a quasi-isomorphism: the cone of the induced chain map is acyclic
                if kind !== :raw
                    φ = simplicial_morphism_chain_map(quotient_map(raw, X), Craw, C)
                    cn = cone(φ)
                    @test all(n -> homology_group(cn, n) == AbelianGroup(0, Int[]), 0:dim + 1)
                end
            end
            @test counts[:raw] == f_vector(Cref)
            fv = f_vector(Cref)
            # reduce: one vertex per component and E - V + c edges, every higher cell
            @test counts[:reduce] == (length(fv) == 1 ? [ncomp] : [ncomp, fv[2] - fv[1] + ncomp, fv[3:end]...])
            # contractible: no more cells than reduce in any dimension
            c, r = counts[:contractible], counts[:reduce]
            @test length(c) <= length(r) && all(d -> c[d] <= r[d], 1:length(c))
        end
        @test nondegenerate_counts(input_model(im_sphere(2), :contractible)) == [1, 0, 1]          # S^2 as one vertex and one 2-simplex
        @test_throws ArgumentError input_model(im_sphere(2), :nonsense)
    end
end
