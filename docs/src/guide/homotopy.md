# [Homotopy groups](@id guide-homotopy)

```@meta
CurrentModule = Teocalli
```

[`homotopy_groups`](@ref)`(X, n)` computes ``\pi_{k}(X)`` for ``k = 2, \dots, n``, for a simply connected space ``X``, or a space with a finite fundamental group given by facets. It returns a [`HomotopyResult`](@ref) with one entry for each degree.

```jldoctest homotopy
julia> using Teocalli

julia> r = homotopy_groups(sphere(2), 4; verbose = false);

julia> [homotopy_group(r, k) for k in 2:4]
3-element Vector{AbelianGroup}:
 Z
 Z
 Z/2
```

[`homotopy_group`](@ref)`(r, k)` is the group of degree ``k``, or `nothing` if that degree was not computed. The entries themselves, `r.degrees`, carry the status, the cost and the checks of each degree; see [Conventions](@ref guide-conventions).

## The tower

The method is the Whitehead tower [Whitehead1978](@cite). Write ``X\langle 2\rangle = X``. For each ``k \ge 2`` the stage ``X\langle k+1\rangle`` is the fibre of the map ``X\langle k\rangle \to K(\pi_k, k)``, so its homotopy groups are those of ``X`` in degrees above ``k`` and zero up to ``k``:

```math
K(\pi_k, k-1) \to X\langle k+1\rangle \to X\langle k\rangle \to K(\pi_k, k).
```

Each stage is a fibration over the one before it. Because ``X\langle k\rangle`` is ``(k-1)``-connected, the Hurewicz theorem gives

```math
\pi_k(X) = \pi_k(X\langle k\rangle) = H_k(X\langle k\rangle;\, \mathbb{Z}).
```

Teocalli computes ``H_k(X\langle k\rangle)`` from the effective homology of the stage, never from a table, and it checks that ``H_i(X\langle k\rangle) = 0`` for ``i < k`` as it goes.

```jldoctest homotopy
julia> r = homotopy_groups(sphere(3), 4; verbose = false);

julia> [homotopy_group(r, k) for k in 2:4]
3-element Vector{AbelianGroup}:
 0
 Z
 Z/2
```

The homology of each stage that a degree used is part of the result, in `d.stage_homology`.

Each stage kills all of ``\pi_{k}`` at once (`route = :product`, the default). With `route = :summand` it kills one cyclic summand at a time and builds one fibration for each; the groups are the same, the towers are different. Passing `identities = :sampled` (or `:all`) checks the identities of the reductions of every stage on a sample of generators, and records the verdict in each degree; it changes no value.

## Spaces other than spheres

[`homotopy_groups`](@ref) takes any [`Space`](@ref) and any simplicial set that is reduced and simply connected.

```jldoctest homotopy
julia> r = homotopy_groups(complex_projective_space(2), 5; verbose = false);

julia> [homotopy_group(r, k) for k in 2:5]
4-element Vector{AbelianGroup}:
 Z
 0
 0
 Z
```

Here ``\pi_{n}(\mathbb{CP}^{2}) = \pi_{n}(S^{5})`` for ``n \ge 3``, and the fibration ``S^{1} \to S^{5} \to \mathbb{CP}^{2}`` accounts for ``\pi_{2} = \mathbb{Z}``.

```jldoctest homotopy
julia> r = homotopy_groups(moore_space(5, 2), 3; verbose = false);

julia> [homotopy_group(r, k) for k in 2:3]
2-element Vector{AbelianGroup}:
 Z/5
 Z/5
```

A degree that does not fit in the memory or time you allow is reported as `over_budget` with the `limit` that stopped it, and the degrees above it as `not_computed`; see [Limits, interrupts and long runs](@ref guide-limits).

## The ``\pi_1`` gate

A list of facets is not known to be simply connected, so [`homotopy_groups`](@ref)`(facets, n)` first decides the fundamental group of the complex. The gate presents ``\pi_{1}`` by generators and relators from a spanning tree, simplifies the presentation by Tietze moves, and either reaches the trivial presentation (the complex is simply connected) or produces a certificate that ``\pi_{1}`` is not trivial. The gate has three outcomes, recorded as the `pi1` field of the result: `trivial`, `nontrivial` and `unknown`.

```jldoctest homotopy
julia> boundary_of_tetrahedron = [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]];

julia> r = homotopy_groups(boundary_of_tetrahedron, 4; verbose = false);

julia> r.pi1
"trivial"

julia> [homotopy_group(r, k) for k in 2:4]
3-element Vector{AbelianGroup}:
 Z
 Z
 Z/2
```

When the gate says `trivial`, the complex is replaced by a one-vertex model of the same homotopy type (`model = :contractible`, the default, quotients by a contractible subcomplex), because the tower runs on a reduced simplicial set. The `counts` field of the result records the number of simplices of the model in each dimension.

The gate lives in the submodule `Teocalli.Pi1` and can be used on its own, for example to look at the Tietze-simplified presentation.

## [Finite fundamental group](@id guide-covers)

If the gate finds that ``\pi_{1}`` is finite and not trivial, [`homotopy_groups`](@ref) takes the universal cover ``\tilde{X}`` of ``X``, and runs the tower on it. A covering map is an isomorphism on ``\pi_{k}`` for ``k \ge 2``, so ``\pi_{k}(X) = \pi_{k}(\tilde{X})`` [Hatcher2002](@cite).

```jldoctest homotopy
julia> rp2 = [[1, 2, 4], [1, 2, 6], [1, 3, 5], [1, 3, 6], [1, 4, 5],
              [2, 3, 4], [2, 3, 5], [2, 5, 6], [3, 4, 6], [4, 5, 6]];   # the 6-vertex ℝP²

julia> U = universal_cover(rp2);

julia> U.status, U.order
(:finite, 2)

julia> r = homotopy_groups(rp2, 4; verbose = false);

julia> [homotopy_group(r, k) for k in 2:4]
3-element Vector{AbelianGroup}:
 Z
 Z
 Z/2
```

The cover of ``\mathbb{RP}^{2}`` is ``S^{2}``, so the groups are those of ``S^{2}``. The result records how they were reached in `r.method`.

A lens space ``L(3, 1)`` has fundamental group ``\mathbb{Z}/3`` and universal cover ``S^{3}``. The facets of a triangulation of it can be built from the join of two 6-cycles, a triangulation of ``S^{3}``: take its barycentric subdivision and identify the faces that the rotation of order 3 maps to each other.

```jldoctest homotopy
julia> perms(v) = length(v) <= 1 ? [v] : [vcat(v[i], r) for i in eachindex(v) for r in perms(v[setdiff(eachindex(v), i)])];

julia> function lens_space_facets(p, q)
           m = 2p                                    # two cycles of m vertices; their join triangulates S^3
           a(i) = mod(i, m) + 1
           b(j) = m + mod(j, m) + 1
           join_facets = [[a(i), a(i + 1), b(j), b(j + 1)] for i in 0:m-1 for j in 0:m-1]
           rotate(t, v) = v <= m ? a(v - 1 + 2t) : b(v - m - 1 + 2q * t)   # the cyclic group of order p
           orbit_rep(face) = minimum(sort([rotate(t, v) for v in face]) for t in 0:p-1)
           ids = Dict{Vector{Int},Int}()
           id(face) = get!(ids, orbit_rep(face), length(ids) + 1)
           chains = [[id(sort(order[1:k])) for k in 1:4] for f in join_facets for order in perms(f)]
           return sort!(unique(sort.(chains)))
       end;

julia> L = lens_space_facets(3, 1);

julia> length(L)
288

julia> U = universal_cover(L);

julia> U.status, U.order
(:finite, 3)

julia> r = homotopy_groups(L, 3; verbose = false);

julia> [homotopy_group(r, k) for k in 2:3]
2-element Vector{AbelianGroup}:
 0
 Z
```

Here ``\pi_{2} = 0`` and ``\pi_{3} = \mathbb{Z}`` are those of ``S^{3}``.

[`universal_cover`](@ref)`(facets)` returns a [`UniversalCover`](@ref), which does the following.

1. It simplifies the edge-path presentation of ``\pi_{1}`` by Tietze moves.
2. It enumerates the cosets of the trivial subgroup by Todd–Coxeter coset enumeration [HoltEickOBrien2005](@cite), stopping at `exec.coset_limit` live cosets or at the time limit. A complete table is the regular permutation representation of the group on its elements.
3. It lifts the permutations to the original generators, builds the facets of the cover on the vertices ``(v, g)``, and checks the cover: it is connected, the gate says it is simply connected, and the deck transformations are automorphisms of it.

`U.status` is `:trivial`, `:finite`, `:infinite` (the abelianization has positive free rank), `:over_coset_limit`, `:over_budget` or `:undecided`. The certificate of the coset table proves that the group has a normal subgroup of index ``N``; that the order is ``N`` comes from the cover being simply connected, which the gate on the cover shows.

[`deck_action_check`](@ref)`(U)` is an independent check, not run by default: the Lefschetz number of every nontrivial deck transformation must vanish, and the traces of the deck group on ``H_*(\tilde{X};\, \mathbb{Q})`` must give the ranks of ``H_*(X;\, \mathbb{Q})``.

### Sizes, and the wedge route

The cover has ``|\pi_{1}|`` times as many simplices as ``X``. `ExecutionConfig(coset_limit = …, cover_limit = …)` set the most live cosets and the most simplices of a cover on which a tower is started. A group or cover over the limit leaves every degree `not_computed`, with the limit in the reason.

For a complex of dimension 2 with finite ``\pi_{1}`` of order ``|G|``, the cover has the homotopy type of a wedge of ``r = |G|\,\chi(X) - 1`` two-spheres, by the Hurewicz theorem and Whitehead's theorem [Hatcher2002](@cite). With `via = :wedge` the tower runs on that wedge instead of on the cover, and the result records the theorem used and the checked rank of ``H_{2}`` of the cover.

### What is not covered

- Only complexes given by facets (a vector of facets, a facet file, a [`facet_space`](@ref)) have a universal cover. A bare simplicial set such as `real_projective_space(n)` has its ``\pi_{1}`` known to be non-trivial but no facets to cover, so its degrees are `not_computed`, with the reason.
- A disconnected complex is refused: take a component.
- An infinite ``\pi_{1}`` is reported with its reason. It is certified infinite only when its abelianization has positive free rank; a perfect infinite group stops at the coset limit.
