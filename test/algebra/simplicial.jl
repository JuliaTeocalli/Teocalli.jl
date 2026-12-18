# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: the simplicial chain complex of a facet list.
using Test
using Teocalli
using Teocalli: simplicial_chain_complex, f_vector, euler_characteristic, generator_count, basis, check_dd, dmatrix, differential_of_generator, generator_terms,
    terms, read_facets

subsets(n, k) = k == 0 ? [Int[]] : [vcat(s, [v]) for v in 1:n for s in subsets(v - 1, k - 1)]
simplex_boundary(d) = [collect(s) for s in subsets(d + 2, d + 1)]          # boundary of the (d+1)-simplex = d-sphere
torus7 = [sort([i % 7, (i + 1) % 7, (i + 3) % 7]) for i in 0:6]; append!(torus7, [sort([i % 7, (i + 2) % 7, (i + 3) % 7]) for i in 0:6])
rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]]

@testset "simplicial chain complexes" begin
    @testset "f-vectors and Euler characteristics" begin
        for (facets, f, chi) in [([[0]], [1], 1), ([[0], [1]], [2], 2), ([[0, 1]], [2, 1], 1),
                                 (simplex_boundary(1), [3, 3], 0), (simplex_boundary(2), [4, 6, 4], 2),
                                 (simplex_boundary(3), [5, 10, 10, 5], 0), (torus7, [7, 21, 14], 0), (rp2, [6, 15, 10], 1),
                                 ([[1, 2, 3, 4]], [4, 6, 4, 1], 1)]
            C = simplicial_chain_complex(facets)
            @test f_vector(C) == f
            @test euler_characteristic(C) == chi
            @test check_dd(C, 10)
        end
    end
    @testset "differential" begin
        v(args...) = ntuple(j -> j <= length(args) ? Int32(args[j]) : Int32(-1), 3)
        C = simplicial_chain_complex([[3, 1, 2]])                    # facets are sorted: d[123] = [23] - [13] + [12]
        @test basis(C, 2) == [v(1, 2, 3)]
        @test sort(generator_terms(C, differential_of_generator(C, 2, 1))) == sort([(v(2, 3), 1), (v(1, 3), -1), (v(1, 2), 1)])
        D = simplicial_chain_complex([[0, 1]])                       # d[01] = [1] - [0]
        @test Matrix(dmatrix(D, 1)) == reshape([-1, 1], 2, 1)
    end
    @testset "shape is independent of facet order, redundancy and Int widths" begin
        a = simplicial_chain_complex(rp2); b = simplicial_chain_complex(reverse(rp2))
        @test [basis(a, n) for n in 0:2] == [basis(b, n) for n in 0:2]
        c = simplicial_chain_complex(vcat(rp2, [[1, 2], [4]]))      # non-maximal facets add nothing
        @test f_vector(c) == f_vector(a)
        @test Matrix(dmatrix(a, 2)) == Matrix(dmatrix(b, 2))
        @test_throws ArgumentError simplicial_chain_complex(Vector{Int}[])
        @test_throws ArgumentError simplicial_chain_complex([[1, 1]])
        @test_throws ArgumentError simplicial_chain_complex([[-1, 2]])
    end
    @testset "from a facet file" begin
        f = tempname()
        write(f, "1,2,3\n1,2,4\n\n3,4,5\n")                  # a facet file: one facet per line, comma-separated vertex ids, blank lines skipped
        C = simplicial_chain_complex(f)
        @test f_vector(C) == [5, 8, 3] && euler_characteristic(C) == 0 && check_dd(C, 2)
        rm(f)
    end
end
