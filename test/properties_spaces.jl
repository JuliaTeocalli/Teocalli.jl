# SPDX-License-Identifier: GPL-3.0-or-later
# Property tests on spaces: the invariances a homology computation must have, over random finite simplicial complexes and simplicial sets (generators.jl).
# The includer defines `PROPERTY_EXAMPLES` and `PROPERTY_SEED` (see properties.jl). Each property compares two routes that share no code beyond the chain complexes' homology:
#   - the oriented simplicial chain complex of the facets (`simplicial_chain_complex`) against the normalized chains of the simplicial sets `input_model` builds;
#   - the quotient X/A (`quotient_model`) against the relative complex C(X)/C(A) written down here from the faces;
#   - the double mapping cylinder (`pushout`) of two inclusions against the union;
#   - the chain map of a simplicial map (`simplicial_morphism_chain_map`, degeneracies) against the oriented formula.
using Test
using Random
using Supposition, Supposition.Data
using Teocalli
using Teocalli: AbelianGroup, homology_group, simplicial_chain_complex, input_model, quotient_model, closure_of, simplicial_set_chain_complex, simplicial_set_failures, check_dd, dmatrix, simplicial_pushout,
    simplicial_morphism_chain_map, SimplicialMorphism, AbstractSimplex, complex_from_matrices, generator, interner, generator_terms, apply_to_generator, generator_count, ModelInfo, Subcomplex
isdefined(Main, :GENERATORS_LOADED) || include(joinpath(@__DIR__, "generators.jl"))
isdefined(Main, :random_complex_data) || include(joinpath(@__DIR__, "algebra", "helpers.jl"))

const PROPERTY_DB = isdefined(Main, :PROPERTY_DB) ? Main.PROPERTY_DB : Supposition.DirectoryDB(joinpath(@__DIR__, "SuppositionDB"))

top_dimension_of(fs) = maximum(length, fs) - 1
hom(C, top; kw...) = [homology_group(C, n; kw...) for n in 0:top]
hom_complex(fs, top = top_dimension_of(fs); kw...) = hom(simplicial_chain_complex(fs), top; kw...)
raw_model(fs) = input_model(fs, :raw)
hom_model(fs, kind, top = top_dimension_of(fs); kw...) = hom(simplicial_set_chain_complex(input_model(fs, kind)), top; kw...)

"The relative chain complex C(X)/C(A) of the complexes with the given facets, written from the oriented faces."
function relative_complex(X, A)
    F = faces_by_dim(X); inA = Set(reduce(vcat, faces_by_dim(A)))
    gens = [[s for s in Fd if !(s in inA)] for Fd in F]
    idx = [Dict(s => i for (i, s) in enumerate(g)) for g in gens]
    top = length(F) - 1
    mats = Matrix{Int}[]
    for n in 1:top
        M = zeros(Int, length(gens[n]), length(gens[n + 1]))
        for (j, s) in enumerate(gens[n + 1]), i in 0:n
            t = s[[k for k in eachindex(s) if k != i + 1]]
            haskey(idx[n], t) && (M[idx[n][t], j] += iseven(i) ? 1 : -1)
        end
        push!(mats, M)
    end
    return complex_from_matrices(length.(gens), mats; name = "C(X)/C(A)")
end

"The simplicial morphism of the raw models of K and L induced by a monotone vertex map: a simplex goes to its image, degenerate where consecutive vertices coincide."
function map_of_raw_models(K, L, phi)
    XK = raw_model(K); XL = raw_model(L)
    ci = XK.info::ModelInfo; li = XL.info::ModelInfo
    simplex_rule = function (m, g)
        s = ci.cells[m + 1][g]
        img = [phi[Int(v)] for v in s]
        t = Int32.(unique(img))
        degeneracy = 0
        for j in 1:m
            img[j] == img[j + 1] && (degeneracy |= 1 << (j - 1))
        end
        return AbstractSimplex{Int32}(degeneracy, li.idx[length(t)][t])
    end
    return SimplicialMorphism{Int32,Int32}("phi", XK, XL, simplex_rule), XK, XL
end

"The inclusion of the raw model of A into the raw model of X (A a subcomplex of X)."
function inclusion_of_raw_models(A, X)
    XA = raw_model(A); XX = raw_model(X)
    ai = XA.info::ModelInfo; xi = XX.info::ModelInfo
    return SimplicialMorphism{Int32,Int32}("incl", XA, XX, (m, g) -> AbstractSimplex{Int32}(0, xi.idx[m + 1][ai.cells[m + 1][g]])), XA, XX
end

@testset "space properties ($(PROPERTY_EXAMPLES) generated examples each, seed $(PROPERTY_SEED))" begin
    # the reference helpers on unsorted facets (relabel leaves them unsorted): the edge {0, 2} shared by both triangles is one face (weekly run of 2026-12-28, issue #16)
    @test euler_char([[10], [2, 13, 0], [9, 0, 2]]) == euler_char([[0], [1, 2, 4], [1, 3, 4]]) == 2

    # the generators themselves: the models are simplicial sets, one barycentric subdivision keeps the Euler characteristic, a connected pair really is one
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function generated_spaces_are_valid(p = PAIR)
        X, A = p.X, p.A
        top = top_dimension_of(X)
        Q = quotient_model(Vector{Int32}[Int32.(f) for f in X], [closure_of(Vector{Int32}[Int32.(f) for f in A])])
        ok = isempty(simplicial_set_failures(raw_model(X), top + 1)) && isempty(simplicial_set_failures(Q, top + 1)) && check_dd(simplicial_set_chain_complex(Q), top + 1)
        ok &= issubset(Set(reduce(vcat, faces_by_dim(A))), Set(reduce(vcat, faces_by_dim(X))))
        ok & (length(X) > 3 || euler_char(barycentric(X)) == euler_char(X))
    end

    # homology does not depend on the labels of the vertices, nor on the order of the facets or of the vertices in them, nor on the model, nor on the elimination switch
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function homology_invariant_under_relabelling_and_model(fs = FACETS, seed = RELABEL)
        top = top_dimension_of(fs)
        ref = hom_complex(fs)
        fs2 = relabel(fs, seed)
        ok = hom_complex(fs2) == ref && hom_complex(fs; eliminate = false) == ref
        for kind in (:raw, :reduce, :contractible)
            ok &= hom_model(fs2, kind) == ref && hom_model(fs, kind; eliminate = false) == ref
        end
        ok & (euler_char(fs2) == euler_char(fs))
    end

    # one barycentric subdivision has the homology of the complex
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function homology_invariant_under_subdivision(fs = SMALL_FACETS)
        sd = barycentric(fs)
        top = top_dimension_of(fs)
        hom_complex(sd, top) == hom_complex(fs) && hom_model(sd, :contractible, top) == hom_complex(fs) && euler_char(sd) == euler_char(fs)
    end

    # X/A by quotient_model against the relative complex: H_n(X/A) = H_n(X, A) for n >= 1, and one more component than the relative complex has in degree 0
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function quotient_homology_is_relative_homology(p = PAIR)
        X, A = p.X, p.A
        top = top_dimension_of(X)
        Q = quotient_model(Vector{Int32}[Int32.(f) for f in X], [closure_of(Vector{Int32}[Int32.(f) for f in A])])
        HQ = hom(simplicial_set_chain_complex(Q), top)
        HR = hom(relative_complex(X, A), top)
        HR2 = hom(relative_complex(X, A), top; eliminate = false)
        HR == HR2 && HQ[2:end] == HR[2:end] && HQ[1].torsion == HR[1].torsion && HQ[1].free_rank == HR[1].free_rank + 1
    end

    # the double mapping cylinder of two inclusions A -> X, A -> Y of subcomplexes of K with X ∪ Y = K, X ∩ Y = A has the homology of K
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function pushout_of_inclusions_is_the_union(g = GLUING)
        f1, XA, XX = inclusion_of_raw_models(g.A, g.X)
        f2, _, _ = inclusion_of_raw_models(g.A, g.Y)
        f2 = SimplicialMorphism{Int32,Int32}("incl", XA, raw_model(g.Y), f2.simplex_rule)
        f1 = SimplicialMorphism{Int32,Int32}("incl", XA, XX, f1.simplex_rule)
        P = simplicial_pushout(f1, f2)
        top = top_dimension_of(g.K)
        hom(simplicial_set_chain_complex(P), top + 1) == vcat(hom_complex(g.K), [AbelianGroup(0, Int[])])
    end

    # the chain map of a simplicial map: it commutes with d, and it is the oriented formula (a simplex goes to its image, or to zero if two vertices meet)
    @check max_examples = PROPERTY_EXAMPLES db = PROPERTY_DB rng = Xoshiro(PROPERTY_SEED) function simplicial_map_chain_map(s = SMAP)
        f, XK, XL = map_of_raw_models(s.K, s.L, s.phi)
        CK = simplicial_set_chain_complex(XK); CL = simplicial_set_chain_complex(XL)
        F = simplicial_morphism_chain_map(f, CK, CL)
        top = top_dimension_of(s.K)
        ci = XK.info::ModelInfo; li = XL.info::ModelInfo
        ok = true
        for n in 0:top
            for id in 1:generator_count(CK, n)
                src = ci.cells[n + 1][Int(generator(interner(CK, n), id))]
                img = [s.phi[Int(v)] for v in src]
                got = Dict(li.cells[n + 1][Int(g)] => k for (g, k) in generator_terms(CL, apply_to_generator(F, n, id)))
                want = allunique(img) ? Dict(Int32.(img) => 1) : Dict{Vector{Int32},Int}()
                ok &= got == want
            end
        end
        # F d = d F on every generator, through the chain complexes' own differentials
        for n in 1:top, id in 1:generator_count(CK, n)
            dterms = Teocalli.terms(Teocalli.differential_of_generator(CK, n, id))
            a = Dict{Int32,Int}()
            for (j, k) in dterms, (i2, k2) in Teocalli.terms(Teocalli.apply_to_generator(F, n - 1, j))
                a[Int32(i2)] = get(a, Int32(i2), 0) + k * k2
            end
            b = Dict{Int32,Int}()
            for (i2, k2) in Teocalli.terms(Teocalli.apply_to_generator(F, n, id)), (i3, k3) in Teocalli.terms(Teocalli.differential_of_generator(CL, n, i2))
                b[Int32(i3)] = get(b, Int32(i3), 0) + k2 * k3
            end
            filter!(kv -> kv[2] != 0, a); filter!(kv -> kv[2] != 0, b)
            ok &= a == b
        end
        ok
    end
end
