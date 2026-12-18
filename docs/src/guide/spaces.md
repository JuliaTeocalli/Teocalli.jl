# [Spaces and constructions](@id guide-spaces)

```@meta
CurrentModule = Teocalli
```

A [`Space`](@ref) is a simplicial set together with its effective homology and what is known about its fundamental group. You build one from a named space, from a list of facets or a file, or from other spaces, and give it to an invariant such as [`space_homology`](@ref) or [`homotopy_groups`](@ref).

```jldoctest spaces
julia> using Teocalli

julia> using Teocalli: wedge, product

julia> X = complex_projective_space(2);

julia> space_homology(X, 4)
5-element Vector{AbelianGroup}:
 Z
 0
 Z
 0
 Z
```

`space_homology(X, n)` returns ``H_{0}, \dots, H_{n}`` as a vector of groups.

## Named spaces

| Call | Space |
|:--|:--|
| [`sphere`](@ref)`(n)` | the sphere ``S^{n}``, with one vertex and one ``n``-simplex |
| [`moore_space`](@ref)`(m, n)` | the Moore space ``M(\mathbb{Z}/m, n)``, for every ``m \ge 2`` and ``n \ge 1`` |
| [`real_projective_space`](@ref)`(n)` | ``\mathbb{RP}^{n}`` |
| [`stunted_projective_space`](@ref)`(n, m)` | ``\mathbb{RP}^{n}/\mathbb{RP}^{m}``, for ``0 \le m < n``; `m = 0` gives ``\mathbb{RP}^{n}`` |
| [`complex_projective_space`](@ref)`(n)` | ``\mathbb{CP}^{n}`` for ``n = 1, 2, 3``, as published triangulations |
| [`quaternionic_projective_space`](@ref)`(n)` | ``\mathbb{HP}^{n}`` for ``n = 1, 2``, as published triangulations |
| [`em_space`](@ref)`(G, n)` | the Eilenberg–MacLane space ``K(G, n)``; see [Homology of Eilenberg–MacLane spaces](@ref guide-em) |
| [`point_space`](@ref)`()` | a point |

The triangulations of ``\mathbb{CP}^{2}`` (9 vertices), ``\mathbb{CP}^{3}`` (30 vertices) and ``\mathbb{HP}^{2}`` (15 vertices) are the ones from the literature ([KuhnelBanchoff1983](@cite) for ``\mathbb{CP}^{2}``, [BrehmKuhnel1992](@cite) for the 15-vertex triangulation of an 8-manifold that is ``\mathbb{HP}^{2}``); the test suite checks each against what its source states (``f``-vector, pseudomanifold property, links of vertices, homology). ``\mathbb{CP}^{n}`` for ``n \ge 4`` and ``\mathbb{HP}^{n}`` for ``n \ge 3`` have no small triangulation built in and throw an `ArgumentError`; load a triangulation of your own as described below.

```jldoctest spaces
julia> space_homology(real_projective_space(3), 3)
4-element Vector{AbelianGroup}:
 Z
 Z/2
 0
 Z

julia> space_homology(stunted_projective_space(5, 2), 5)
6-element Vector{AbelianGroup}:
 Z
 0
 0
 Z/2
 0
 Z
```

## Spaces from facets

A simplicial complex is given by its maximal faces, called facets, as lists of vertex labels.

```jldoctest spaces
julia> tetrahedron_boundary = [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]];

julia> S = facet_space(tetrahedron_boundary);

julia> space_homology(S, 3)
4-element Vector{AbelianGroup}:
 Z
 0
 Z
 0
```

- [`facet_space`](@ref)`(facets)` takes the facets as a vector of vectors. `facet_space(path)` reads a facet file with one facet on each line and the vertices separated by commas.
- [`read_lutz`](@ref)`(path)` reads the complexes of a file in the format of F. H. Lutz's library of triangulations, `name=[[1,2,3],[1,2,4],…]`, one or more to a file; [`lutz_spaces`](@ref)`(path)` returns them as spaces. [`parse_lutz`](@ref) does the same for a string.

A space from facets keeps them. [`homotopy_groups`](@ref) then first tests the fundamental group of the complex, as described in [Homotopy groups](@ref guide-homotopy). A complex with more than one vertex is reduced to a one-vertex model before the homotopy groups are computed; this does not change the homotopy type.

## [Constructions](@id guide-constructions)

| Call | Result | 
|:--|:--|
| [`suspension`](@ref)`(X)` | the reduced suspension ``\Sigma X`` |
| [`wedge`](@ref)`(X, Y, …)` (or `X ∨ Y`) | the wedge ``X \vee Y \vee \cdots``, pointed |
| [`product`](@ref)`(X, Y, …)` (or `X × Y`) | the Cartesian product |
| [`cofiber`](@ref)`(f)` | the mapping cone ``Y \cup_f CX`` of a pointed map ``f : X \to Y`` |
| [`pushout`](@ref)`(f, g)` | the pointed pushout of ``f : X \to Y`` and ``g : X \to Z`` |
| [`skeleton`](@ref)`(X, k)` | the ``k``-skeleton of ``X`` |
| [`quotient`](@ref)`(inclusion)` | the quotient ``X/A`` of a subcomplex ``A \subset X`` |

Each construction carries the effective homology of its pieces, so the invariants work on it without building a new chain complex from scratch. The product uses the Eilenberg–Zilber reduction, the suspension and the pushouts use the matching algebraic constructions.

```jldoctest spaces
julia> W = wedge(Space(sphere(2)), Space(sphere(3)));

julia> space_homology(W, 4)
5-element Vector{AbelianGroup}:
 Z
 0
 Z
 Z
 0

julia> P = product(Space(sphere(2)), Space(sphere(2)));

julia> space_homology(P, 4)
5-element Vector{AbelianGroup}:
 Z
 0
 Z^2
 0
 Z

julia> space_homology(suspension(real_projective_space(2)), 3)
4-element Vector{AbelianGroup}:
 Z
 0
 Z/2
 0
```

The suspension of ``\mathbb{RP}^{2}`` is the Moore space ``M(\mathbb{Z}/2, 2)``, which the last example confirms through its homology.

### Wedges and products of many spaces

`wedge(X...)` and `product(X...)` take any number of spaces and combine them as a balanced tree. Use them, not a repeated two-argument call:

```julia
wedge(fill(Space(sphere(2)), 8)...)        # good: one call, a balanced tree
foldl(∨, fill(Space(sphere(2)), 8))        # avoid: a left fold of two-argument wedges
```

The type of a space built by a left fold records every fold, so the compile time of the first computation on it grows steeply with the number of folds. See [Known limitations](@ref known-limitations) on the home page.

### Maps and quotients

[`simplicial_map`](@ref)`(X, Y, images)` builds a simplicial map from data: `images` gives the image of every nondegenerate simplex. Every face identity and the base point are checked, and a map that fails is refused with the identities that fail. [`cofiber`](@ref) of the degree-``p`` map from a circle with ``p`` edges onto the one-vertex circle is the Moore space ``M(\mathbb{Z}/p, 1)``.

[`quotient`](@ref)`(inclusion; route = :collapse)` collapses a subcomplex ``A`` that contains every vertex of ``X``; `route = :cofiber` takes the cofiber of the inclusion, which is ``X/A`` up to homotopy and works for any subcomplex. [`skeleton_inclusion`](@ref)`(X, k)` is the inclusion of the ``k``-skeleton, to be used with `quotient`.

### Moore spaces and stunted projective spaces

``M(\mathbb{Z}/m, n)`` is [`moore_space`](@ref)`(m, n)`; ``\mathbb{RP}^{n}/\mathbb{RP}^{m}`` is [`stunted_projective_space`](@ref)`(n, m)`. Both can be suspended, wedged, multiplied and given to any invariant. `moore_space` and `sphere` return simplicial sets; `Space(X)` makes the [`Space`](@ref) that [`space_homology`](@ref) takes, and the constructions below do it themselves.

```jldoctest spaces
julia> space_homology(Space(moore_space(6, 2)), 3)
4-element Vector{AbelianGroup}:
 Z
 0
 Z/6
 0
```

## The fundamental group of a construction

The fundamental group of a construction is tracked as trivial, non-trivial or unknown, by van Kampen's theorem and cellular approximation. A space whose ``\pi_{1}`` is known to be non-trivial (``\mathbb{RP}^{n}``, a wedge with a circle) is refused by the Whitehead tower, with the reason; see [Finite fundamental group](@ref guide-covers) for the case of a finite ``\pi_{1}``. A space whose ``\pi_{1}`` is unknown is computed with ``\pi_{1}`` recorded as "assumed": ``H_{1} = 0`` is checked, but ``\pi_{1} = 0`` is not.
