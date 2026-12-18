# SPDX-License-Identifier: GPL-3.0-or-later
# Fast tests: builtin spheres, Moore spaces, standard simplices.
using Test
using JSON3
using Teocalli
using Teocalli: AbelianGroup, AbstractSimplex, sphere, moore, delta, delta_infinity, simplicial_set_chain_complex, check_simplicial_set, homology_group, check_dd, generator_count,
    differential_of_generator, dmatrix, face, simplicial_set, interner, intern!, generator_terms, is_effective, mask, group_dict, euler_characteristic

G(r, t...) = AbelianGroup(r, collect(Int, t))

@testset "special simplicial sets" begin
    @testset "spheres" begin
        for n in 1:6
            S = sphere(n); C = simplicial_set_chain_complex(S)
            @test check_simplicial_set(S, n + 1) && check_dd(C, n + 1)
            @test [homology_group(C, k) for k in 0:n + 1] == [G(1); [k == n ? G(1) : G(0) for k in 1:n + 1]]
            @test [generator_count(C, k) for k in 0:n + 1] == [k == 0 || k == n ? 1 : 0 for k in 0:n + 1]
        end
        @test face(sphere(3), 2, AbstractSimplex{Int32}(0, Int32(1)), 3) == AbstractSimplex{Int32}(mask(2), Int32(1))
        @test_throws ArgumentError sphere(0)
    end

    @testset "Moore spaces" begin
        for (p, n) in [(1, 1), (2, 1), (2, 2), (3, 3), (3, 4), (4, 5), (5, 7), (2, 6)]
            M = moore(p, n); C = simplicial_set_chain_complex(M)
            @test check_simplicial_set(M, n + 1) && check_dd(C, n + 1)
            @test [homology_group(C, k) for k in 0:n + 2] == [G(1); [k == n && p > 1 ? G(0, p) : G(0) for k in 1:n + 2]]
            # in the accepted range the explicit boundary is the alternating sum of the faces
            noexp = simplicial_set(Int32; face = M.face, basis = M.basis, base_point = M.base_point)
            @test Matrix(dmatrix(simplicial_set_chain_complex(noexp), n + 1)) == Matrix(dmatrix(C, n + 1))
        end
        # moore is refused below n + 1 = 2p - 2: there the faces of its three simplices would give the boundary min(floor((n+1)/2)+1, p) M, not p M
        @test_throws ArgumentError moore(5, 2)
        @test_throws ArgumentError moore(3, 2)
        @test_throws ArgumentError moore(0, 3)
        @test_throws ArgumentError moore(2, 0)
    end

    @testset "standard simplices" begin
        for n in 0:4
            D = delta(n); C = simplicial_set_chain_complex(D)
            @test check_simplicial_set(D, n) && check_dd(C, n + 1)
            @test [generator_count(C, k) for k in 0:n] == [binomial(n + 1, k + 1) for k in 0:n]
            @test [homology_group(C, k) for k in 0:n + 1] == [G(1); fill(G(0), n + 1)]
            noexp = simplicial_set(Int; face = D.face, basis = D.basis, base_point = 1)
            @test all(Matrix(dmatrix(simplicial_set_chain_complex(noexp), k)) == Matrix(dmatrix(C, k)) for k in 1:n)
        end
        @test delta(2).basis(1) == [3, 5, 6] && delta(2).basis(2) == [7]
        @test face(delta(2), 0, AbstractSimplex{Int}(0, 7), 2) == AbstractSimplex{Int}(0, 6) && face(delta(2), 2, AbstractSimplex{Int}(0, 7), 2) == AbstractSimplex{Int}(0, 3)
        # Delta^infinity: locally effective, the boundary of {0,1,2} is {1,2} - {0,2} + {0,1}
        Di = delta_infinity(); Ci = simplicial_set_chain_complex(Di)
        @test !is_effective(Ci) && !is_effective(Di)
        id = intern!(interner(Ci.graded_module, 2), 7)
        @test sort(generator_terms(Ci, differential_of_generator(Ci, 2, id))) == sort([(6, 1), (5, -1), (3, 1)])
        @test generator_terms(Ci, differential_of_generator(Ci, 3, intern!(interner(Ci.graded_module, 3), Int(0b1111)))) |> sort == sort([(Int(0b1110), 1), (Int(0b1101), -1), (Int(0b1011), 1), (Int(0b0111), -1)])
    end
end
