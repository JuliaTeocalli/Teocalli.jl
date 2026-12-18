# SPDX-License-Identifier: GPL-3.0-or-later
# Disk-pasting: attach one new cell to a chain complex or a simplicial set, with its effective homology extended by the new
# generator in each complex of the equivalence.
#
# The new generator `new` of degree `dimension` comes first in its degree (`new` is below every generator), its boundary is `boundary`, a
# cycle of `C` of degree `dimension - 1` (an error if it is not). For a simplicial set the new
# nondegenerate simplex has the given faces (`dimension + 1` abstract simplices; a bare generator `g` means `AbstractSimplex(0, g)`) and its boundary is the
# alternating sum of the nondegenerate faces; the faces have to satisfy the simplicial identities.
# Effective homology: if E = (L <= T => R) is that of the old complex, the new one has the new generator in each of the three, with boundaries
# `boundary`, `lg boundary` and `rf lg boundary`, and the maps
#     lf, lg, rf: new -> new;   lh, rh: new -> 0;   rg: new -> new - rh(lg boundary)
# and the old maps on the old generators.
#
# Notes: (0) the new generator has to be a value that no generator of dimension 0..dimension+2 has: the order of the generators of a degree puts `new` first by
# comparing values, and the generators of a finite set are indices that repeat from one dimension to the next;
# (1) the new generator is a value of the generator type of each complex, so the equivalence takes
# `new_l`, `new_t`, `new_r`; (2) a simplicial set built here has an explicit boundary `boundary` (`SimplicialSet.boundary`) whose old part is the boundary of the old
# simplicial set; (3) the faces of a new simplex are checked against the simplicial identities for that simplex only (the old set is not
# rechecked); (4) the maps are `:generator` and memoised.

"""
    chain_complex_disk_pasting(C, dimension, new, boundary; name) -> ChainComplex

`C` with one more generator `new` of degree `dimension >= 1`, of boundary `boundary` (a combination of degree `dimension - 1` of `C` with `d boundary = 0`), placed first in its degree.
"""
function chain_complex_disk_pasting(C::ChainComplex{G}, dimension::Integer, new::G, boundary::Combination; name::AbstractString = "$(C.name)+$(new)") where {G}
    dimension >= 1 || throw(ArgumentError("chain_complex_disk_pasting: dmns = $dimension < 1"))
    boundary.degree == dimension - 1 || throw(ArgumentError("chain_complex_disk_pasting: the boundary has degree $(boundary.degree), expected $(dimension - 1)"))
    iszero(differential_of_combination(C, boundary)) || throw(ArgumentError("chain_complex_disk_pasting: the given boundary has a non-null boundary"))
    M = C.graded_module
    if is_effective(M)
        # the order puts `new` first by comparing generator values, whatever their degree: `new` must be a value no generator of a nearby degree has
        for n in M.mindeg:min(dimension + 2, M.maxdeg)
            new in basis(M, n) && throw(ArgumentError("chain_complex_disk_pasting: $new is already a generator (of degree $n): generators are compared by value across degrees, take a value no generator has"))
        end
    end
    nb = M.basis === nothing ? nothing : (n -> n == dimension ? vcat(G[new], collect(G, basis(M, n))) : collect(G, basis(M, n)))
    lt = (a, b) -> a == new ? b != new : (b == new ? false : M.lt(a, b))
    M2 = graded_module(G; basis = nb, lt = lt, base_generator = M.base_generator, maxdeg = M.maxdeg, mindeg = M.mindeg, name = String(name))
    bt = Tuple{G,Int}[(g, k) for (g, k) in generator_terms(C, boundary)]
    dfn = function (n, g)
        (n == dimension && g == new) && return bt
        return generator_terms(C, differential_of_generator(C, n, intern!(interner(C, n), g)))
    end
    return chain_complex(M2, dfn; maxdeg = C.maxdeg, name = String(name))
end

"""
    disk_pasting(X, dimension, new, faces; name) -> SimplicialSet

`X` with one more nondegenerate simplex `new` of dimension `dimension >= 1` with the given `faces` (`dimension + 1` abstract simplices or bare generators).
Throws `ArgumentError` if the faces do not satisfy the simplicial identities or if the boundary is not a cycle.
"""
function disk_pasting(X::SimplicialSet{G}, dimension::Integer, new::G, faces::AbstractVector; name::AbstractString = "$(X.name)+$(new)") where {G}
    dimension >= 1 || throw(ArgumentError("disk_pasting: dmns = $dimension < 1"))
    length(faces) == dimension + 1 || throw(ArgumentError("disk_pasting: $(length(faces)) faces given for a simplex of dimension $dimension (non-coherent arguments)"))
    if is_effective(X)
        for n in 0:min(dimension + 2, X.maxdeg)
            new in X.basis(n) && throw(ArgumentError("disk_pasting: $new is already a generator (of dimension $n): generators are compared by value across dimensions, take a value no generator has"))
        end
    end
    fs = AbstractSimplex{G}[f isa AbstractSimplex ? f : AbstractSimplex{G}(0, f) for f in faces]
    face_fn = (i, m, g) -> (m == dimension && g == new) ? fs[i + 1] : X.face(i, m, g)
    nb = X.basis === nothing ? nothing : (n -> n == dimension ? vcat(G[new], collect(G, X.basis(n))) : collect(G, X.basis(n)))
    lt = (a, b) -> a == new ? b != new : (b == new ? false : X.lt(a, b))
    CX = simplicial_set_chain_complex(X)
    # the boundary of the new simplex: the nondegenerate faces with alternating signs
    bt = Tuple{G,Int}[(f.geometric_simplex, iseven(i) ? -1 : 1) for (i, f) in enumerate(fs) if f.degeneracy == 0]
    bar_combination = make_combination(CX, dimension - 1, bt)
    iszero(differential_of_combination(CX, bar_combination)) || throw(ArgumentError("disk_pasting: the given boundary has a non-null boundary"))
    boundary = function (n, g)
        (n == dimension && g == new) && return bt
        X.boundary === nothing || return X.boundary(n, g)
        return CX.dfn(n, g)
    end
    Y = simplicial_set(G; face = face_fn, basis = nb, lt = lt, base_point = X.base_point, boundary = boundary, maxdeg = X.maxdeg, name = name, info = X.info)
    bad = simplicial_set_failures(Y, dimension; limit = 1, sample = n -> n == dimension ? G[new] : G[])
    isempty(bad) || throw(ArgumentError("disk_pasting: the new simplicial set is not constructed: $(first(bad))"))
    return Y
end

"""
    morphism_disk_pasting(m, new_source, new_target, dimension, new_s, new_im) -> Morphism

`m` extended to `new_source` and `new_target` (the complexes of `chain_complex_disk_pasting`, `m.source` and `m.target` with one more generator): `new_s` goes to the combination
`new_im` (terms `(generator of new_target, coefficient)` of degree `dimension + m.degree`), everything else as `m`.
"""
function morphism_disk_pasting(m::Morphism, new_source::ChainComplex, new_target::ChainComplex, dimension::Integer, new_s, new_im::AbstractVector)
    rule = function (n, id)
        g = generator(interner(new_source, n), id)
        (n == dimension && g == new_s) && return make_combination(new_target, n + m.degree, new_im)
        c = apply_to_generator(m, n, intern!(interner(m.source, n), g))
        return make_combination(new_target, n + m.degree, generator_terms(m.target, c))
    end
    return build_morphism(new_source, new_target, m.degree, rule; strategy = :generator, name = "dp($(m.name))", origin = (:morphism_disk_pasting, m))
end

"""
    equivalence_disk_pasting(E, dimension, boundary; new_l, new_t, new_r, new_left_complex = nothing) -> Equivalence

The equivalence of the disk-pasted complex: `E = (L <= T => R)` with the new generator (`new_l`, `new_t`, `new_r`, of the generator types of the three complexes) of
boundary `boundary` (a cycle of `L`) in `L`, `lg boundary` in `T`, `rf lg boundary` in `R`. Pass `new_left_complex` (the chain complex of the new simplicial set, on the graded module
with the new generator) to use it for the left bottom.
"""
function equivalence_disk_pasting(E::Equivalence, dimension::Integer, boundary::Combination; new_l, new_t, new_r, new_left_complex::Union{Nothing,ChainComplex} = nothing)
    lg, rf, rh = E.left_reduction.g, E.right_reduction.f, E.right_reduction.h
    t_boundary = apply(lg, boundary)
    rb_boundary = apply(rf, t_boundary)
    NL = new_left_complex === nothing ? chain_complex_disk_pasting(E.left_complex, dimension, new_l, boundary) : new_left_complex
    NT = chain_complex_disk_pasting(E.top_complex, dimension, new_t, t_boundary)
    NR = chain_complex_disk_pasting(E.right_complex, dimension, new_r, rb_boundary)
    single(g) = [(g, 1)]
    rg_new = vcat([(new_t, 1)], [(g, -k) for (g, k) in generator_terms(E.top_complex, apply(rh, t_boundary))])
    left_reduction = build_reduction(NT, NL, morphism_disk_pasting(E.left_reduction.f, NT, NL, dimension, new_t, single(new_l)),
                       morphism_disk_pasting(lg, NL, NT, dimension, new_l, single(new_t)),
                       morphism_disk_pasting(E.left_reduction.h, NT, NT, dimension, new_t, Tuple{typeof(new_t),Int}[]); name = "dp.l")
    right_reduction = build_reduction(NT, NR, morphism_disk_pasting(rf, NT, NR, dimension, new_t, single(new_r)),
                       morphism_disk_pasting(E.right_reduction.g, NR, NT, dimension, new_r, rg_new),
                       morphism_disk_pasting(rh, NT, NT, dimension, new_t, Tuple{typeof(new_t),Int}[]); name = "dp.r")
    return build_equivalence(left_reduction, right_reduction; name = "dp($(E.name))", origin = (:equivalence_disk_pasting, E, dimension))
end
