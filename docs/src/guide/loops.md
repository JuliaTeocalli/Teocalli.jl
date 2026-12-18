# [Loop spaces](@id guide-loops)

```@meta
CurrentModule = Teocalli
```

[`loop_homology`](@ref)`(X, maxdeg)` computes ``H_{q}(\Omega X;\, \mathbb{Z})`` for ``q = 0, \dots``, `maxdeg`, for a simply connected space ``X`` with one vertex and no nondegenerate 1-simplex.

```jldoctest loops
julia> using Teocalli

julia> loop_homology(sphere(3), 6; verbose = false)
H_*(Ω S^3; Z), degrees 0..6
  H_0 = Z
  H_1 = 0
  H_2 = Z
  H_3 = 0
  H_4 = Z
  H_5 = 0
  H_6 = Z
  (Teocalli …)
```

``\Omega S^{3}`` has the homology of the divided power algebra on a class of degree 2: one copy of ``\mathbb{Z}`` in each even degree. The fibration ``S^{1} \to S^{5} \to \mathbb{CP}^{2}`` gives ``\Omega\mathbb{CP}^{2} \simeq S^{1} \times \Omega S^{5}``, whose homology the next example reproduces:

```jldoctest loops
julia> r = loop_homology(complex_projective_space(2), 5; verbose = false);

julia> [homology_group(r, q) for q in 0:5]
6-element Vector{AbelianGroup}:
 Z
 Z
 0
 0
 Z
 Z
```

## How it is computed

The loop space is Kan's loop group ``GX`` [Kan1958](@cite). Its effective homology is the cobar construction on the effective homology of ``X``, perturbed through the twisted product ``X \times_\tau GX``. For a finite ``X`` Teocalli uses the minimal reduction of the chain complex of ``X``, which is the smallest. The homology is computed one degree at a time, so a stop at a limit keeps the degrees before it.

[`loop_space`](@ref)`(X)` returns ``\Omega X`` as a [`Space`](@ref) with its effective homology, so iterated loop spaces and the pages of a loop space use the same calls. `loop_space(X; n = 2)` is ``\Omega^{2}X``. Give it a `Space`: `loop_space(Space(sphere(3)))`.

```jldoctest loops
julia> loop_homology(loop_space(Space(sphere(3))), 4; verbose = false)
H_*(Ω ΩS^3; Z), degrees 0..4
  H_0 = Z
  H_1 = Z
  H_2 = Z/2
  H_3 = Z/2
  H_4 = Z/6
  (Teocalli …)
```

The following inputs are refused with an `ArgumentError`, which names the fix:
- a set with more than one vertex (build it from facets with `facet_space(...)`, which reduces to one vertex);
- a set with a nondegenerate 1-simplex;
- a space that is not simply connected by its construction (for example `loop_space(loop_space(Space(sphere(2))))`: ``\Omega S^{2}`` has ``\pi_{1} = \mathbb{Z}``).

## Eilenberg–Moore pages

[`eilenberg_moore_pages`](@ref)`(X, maxdeg)` computes the pages of the Eilenberg–Moore spectral sequence of the cobar filtration, on the same effective homology of ``\Omega X`` that `loop_homology` uses.

```jldoctest loops
julia> eilenberg_moore_pages(sphere(3), 4; verbose = false)
Eilenberg-Moore spectral sequence of Ω S^3, total degrees 0..4: pages 1..1 (E^1 = E^infinity)
  E^1:
    n \ p     -2     -1      0
        0                     Z
        1              ·      ·
        2       ·      Z      ·
        3       ·      ·      ·
        4       Z      ·      ·
  E^infinity:
    n \ p     -2     -1      0
        0                     Z
        1              ·      ·
        2       ·      Z      ·
        3       ·      ·      ·
        4       Z      ·      ·
  H_n(Ω S^3) for n = 0..4: Z, 0, Z, 0, Z
  E^infinity assembles to H_n: yes (5 degrees)
```

- A word of length ``k`` in the cobar construction has filtration ``-k``, so ``p`` runs from ``-n`` to ``0`` in total degree ``n \le`` `maxdeg`.
- `rmax = :converge` (the default) computes pages until the first page equal to ``E^{\infty}`` in every cell. An integer `rmax` computes ``E^{1}`` through ``E^{r}`` with ``r`` up to `rmax` only.
- Each cell ``E^{r}_{p,q}`` carries its group, the invariants of the differential ``d^{r}`` out of it (kernel, image, cokernel, rank over ``\mathbb{Q}``), its status, the reason for any stop, and the width of the integers its linear algebra needed.
- After the pages come ``E^{\infty}, H_{n}(\Omega X)`` computed from the same complex, and the convergence index of each ``n``. The line "``E^{\infty}`` assembles to ``H_{n}``" checks that free ranks add up and that torsion orders multiply.

Cells overflow independently: a cell that does not fit in the integer types used says `overflow` and the other cells go on. A stop at a limit happens at a check point, the cells after it say `not_computed`, and `r.stop` says why. A stop while the filtration is built leaves every cell not computed.

`Teocalli.spectral_sequence_group(r, page, p, q)` (not exported) reads a cell, with `page = 0` or `:infinity` for ``E^{\infty}``. The Eilenberg–Moore pages are also a batch job, `:eilenberg_moore_pages`; see [Many jobs and clusters](@ref guide-clusters).

## In a batch

`loop_homology` is a `Teocalli.Batch` job: `Job(ConstructorInput(:sphere, [3]), :loop_homology; maxdeg = 8)`, or `Job(FacetInput(path), :loop_homology; maxdeg = 6)`.
