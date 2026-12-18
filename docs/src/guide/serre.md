# [Serre pages](@id guide-serre)

```@meta
CurrentModule = Teocalli
```

[`serre_pages`](@ref)`(fibration, maxdeg)` computes the pages ``E^{r}_{p,q}`` of the Serre spectral sequence [Serre1951](@cite) of a fibration ``F \to E \to B``, for ``p, q \ge 0`` and ``p + q \le`` `maxdeg`. Here ``p`` is the degree in the base and ``q`` the degree in the fibre.

There are two kinds of fibration.

- [`path_loop_fibration`](@ref)`(X)` is ``\Omega X \to PX \to X``, for a simply connected ``X`` with one vertex and no nondegenerate 1-simplex (the inputs of [`loop_homology`](@ref)). The model is Kan's twisted product ``X \times_\tau GX``. The total space is contractible, so the pages must converge to ``\mathbb{Z}`` in degree 0 and to nothing elsewhere; this is one of the checks.
- [`tower_fibration`](@ref)`(X, k)` is the stage ``K(\pi_{k}, k-1) \to X\langle k+1\rangle \to X\langle k\rangle`` of the Whitehead tower, for ``k \ge 2``, with ``X\langle 2\rangle = X``. The stage ``X\langle k\rangle`` is built as [`homotopy_groups`](@ref) builds it, and ``\pi_{k} = H_{k}(X\langle k\rangle)`` is computed by the tower, never supplied. If ``\pi_{k}`` is zero there is no fibration at stage ``k``, and `serre_pages` throws an `ArgumentError`.

Nothing is built when the fibration is made; `serre_pages` builds it inside its limits.

## The Hopf fibration

The first stage of the tower of ``S^{2}`` is ``K(\mathbb{Z}, 1) \to S^{2}\langle 3\rangle \to S^{2}``, the Hopf fibration with ``S^{1}`` in place of ``K(\mathbb{Z}, 1)``.

```jldoctest serre
julia> using Teocalli

julia> serre_pages(tower_fibration(sphere(2), 2), 4; verbose = false)
Serre spectral sequence of K(Z,1) → S^2⟨3⟩ → S^2 (stage 2 of the Whitehead tower of S^2), total degrees 0..4: pages 1..3 (E^3 = E^infinity)
  E^1:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    Z    ·    Z    ·     
      0 │    Z    ·    Z    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  E^2:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    Z    ·    Z    ·     
      0 │    Z    ·    Z    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  rank of d^2 over Q: (2,0) 1
  d^2 nonzero from: (2,0) image Z
  E^3:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    ·    ·    Z    ·     
      0 │    Z    ·    ·    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  E^infinity:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    ·    ·    Z    ·     
      0 │    Z    ·    ·    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  H_n(S^2⟨3⟩) for n = 0..4: Z, 0, 0, Z, 0
  check assembly: pass (5)
  check bookkeeping: pass (3)
```

The differential ``d^{2}`` maps ``E^{2}_{2,0} = H_{2}(S^{2})`` onto ``E^{2}_{0,1} = H_{1}(K(\mathbb{Z}, 1))`` isomorphically (its rank is 1): the generator of ``H_{1}`` of the fibre does not survive, so the total space has ``H_{1} = 0``, as it must for a 2-connected cover of ``S^{2}``. The group that remains in total degree 3, ``\mathbb{Z}`` at ``(2,1)``, is ``H_{3}(S^{2}\langle 3\rangle) = \pi_{3}(S^{2})``.

A chart shows each page with ``q`` from the top down and ``p`` across. A dot is a zero group. Below the charts come the ranks of ``d^{r}``, the nonzero differentials, ``E^{\infty}``, and ``H_{n}`` of the total space computed from the same complex.

## The path–loop fibration

```jldoctest serre
julia> serre_pages(path_loop_fibration(sphere(3)), 4; verbose = false)
Serre spectral sequence of ΩS^3 → PS^3 → S^3 (path-loop fibration), total degrees 0..4: pages 1..4 (E^4 = E^infinity)
  E^1:
      4 │    Z                    
      3 │    ·    ·               
      2 │    Z    ·    ·          
      1 │    ·    ·    ·    ·     
      0 │    Z    ·    ·    Z    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  E^2:
      4 │    Z                    
      3 │    ·    ·               
      2 │    Z    ·    ·          
      1 │    ·    ·    ·    ·     
      0 │    Z    ·    ·    Z    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  E^3:
      4 │    Z                    
      3 │    ·    ·               
      2 │    Z    ·    ·          
      1 │    ·    ·    ·    ·     
      0 │    Z    ·    ·    Z    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  rank of d^3 over Q: (3,0) 1
  d^3 nonzero from: (3,0) image Z
  E^4:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    ·    ·    ·    ·     
      0 │    Z    ·    ·    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  E^infinity:
      4 │    ·                    
      3 │    ·    ·               
      2 │    ·    ·    ·          
      1 │    ·    ·    ·    ·     
      0 │    Z    ·    ·    ·    ·
        └─────────────────────────
      q/p     0    1    2    3    4
  H_n(PS^3) for n = 0..4: Z, 0, 0, 0, 0
  check assembly: pass (5)
  check bookkeeping: pass (4)
  check path_loop: pass
```

For ``\Omega S^{3} \to PS^{3} \to S^{3}`` the only nonzero differential is ``d^{3}`` from ``E^{3}_{3,0}`` onto ``E^{3}_{0,2}``, and ``E^{\infty}`` is ``\mathbb{Z}`` at (0, 0) and zero elsewhere.

## Results and checks

A [`SerrePagesResult`](@ref) holds the pages and what was checked about them. With `rmax = :converge` (the default) pages are computed until the first page equal to ``E^{\infty}`` in every cell; an integer computes ``E^{1}`` through ``E^{r}`` with ``r`` up to `rmax`. It holds:
- for each cell its group, the invariants of ``d^{r}`` out of it (kernel, image, cokernel, rank over ``\mathbb{Q}``), its status, the reason for any stop, and the width of the integers used;
- after the pages, ``E^{\infty}, H_{n}`` of the total space, the convergence index of each ``n`` and, for a tower stage, ``\pi_{k}``.

Three checks run on every result, each `pass` or `fail`:
- `assembly`: ``E^{\infty}`` in total degree ``n`` assembles to ``H_{n}`` (free ranks add, torsion orders multiply);
- `bookkeeping`: each ``E^{r+1}_{p,q}`` has the free rank of ``E^{r}_{p,q}`` minus the ranks of the differentials leaving and entering it and, where the groups are finite, the order ``|\ker d^{r}_{\mathrm{out}}| / |\operatorname{im} d^{r}_{\mathrm{in}}|``;
- `path_loop` (path–loop fibrations only): ``E^{\infty}`` is ``\mathbb{Z}`` at (0, 0) and zero elsewhere, and ``H_{n} = 0`` for ``n > 0``.

The tests recompute ``E^{2} = H_{p}(B;\, H_{q}(F))`` from the universal coefficient theorem with [`space_homology`](@ref), the homology of a tower stage, [`loop_homology`](@ref) and [`em_homology`](@ref), and compare ``H_*`` of a tower stage's total space with the stage homology that `homotopy_groups` reports.

Cells overflow independently, as in the Eilenberg–Moore pages. A stop at a limit happens at a check point and the cells after it say `not_computed`; `r.stop` says where and why. `Teocalli.spectral_sequence_group(r, page, p, q)` (not exported) reads a cell, with `page = 0` or `:infinity` for ``E^{\infty}``. `to_dict(r)` is canonical, and the same for any number of workers.

Each tower stage is its own batch job: `Job(ConstructorInput(:sphere, [2]), :serre_pages; maxdeg = 6, fibration = :tower, stage = 3)`, or `fibration = :path_loop` with no stage.

!!! note "A tower stage kills all of π_k"
    A stage of the tower in [`serre_pages`](@ref) is the fibre of the map to ``K(\pi_{k}, k)`` for the whole group ``\pi_{k}``, as in `homotopy_groups` with its default `route = :product`.
