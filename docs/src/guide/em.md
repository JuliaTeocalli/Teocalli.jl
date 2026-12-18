# [Homology of Eilenberg–MacLane spaces](@id guide-em)

```@meta
CurrentModule = Teocalli
```

[`em_homology`](@ref)`(G, n, maxdeg)` computes ``H_{q}(K(G, n);\, \mathbb{Z})`` for ``q = 0, \dots``, `maxdeg`, for any finitely generated abelian group ``G`` and ``n \ge 1``. ``K(G, n)`` is infinite, so this is not a finite computation on a finite chain complex: Teocalli works with the effective homology of the simplicial abelian group that models ``K(G, n)``.

```jldoctest em
julia> using Teocalli

julia> em_homology(Zmod(2), 2, 5; verbose = false)
H_*(K(Z/2, 2); Z), degrees 0..5
  H_0 = Z
  H_1 = 0
  H_2 = Z/2
  H_3 = 0
  H_4 = Z/4
  H_5 = Z/2
  (Teocalli …)
```

```jldoctest em
julia> em_homology(Zmod(2), 3, 6; verbose = false)
H_*(K(Z/2, 3); Z), degrees 0..6
  H_0 = Z
  H_1 = 0
  H_2 = 0
  H_3 = Z/2
  H_4 = 0
  H_5 = Z/2
  H_6 = Z/2
  (Teocalli …)
```

The group ``G`` can be given in several ways: [`Zmod`](@ref)`(m)` for ``\mathbb{Z}/m``, an [`AbelianGroup`](@ref), the integer `0` for ``\mathbb{Z}``, an integer `m` for ``\mathbb{Z}/m``, or a list of orders for a direct sum (`0` standing for ``\mathbb{Z}``).

```jldoctest em
julia> r = em_homology([0, 2, 4], 2, 3; verbose = false);   # K(Z ⊕ Z/2 ⊕ Z/4, 2)

julia> homology_group(r, 2)      # H_2(K(G, 2)) = G
Z ⊕ Z/2 ⊕ Z/4
```

``G`` is split into cyclic factors, `factors = :primary` (prime powers, the default) or `:invariant` (invariant factors). ``K(G, n)`` is then the product of the ``K(\mathbb{Z}/m, n)``, with the effective homology of the product given by the Eilenberg–Zilber reduction. The primary split is much cheaper for groups such as ``\mathbb{Z}/6`` and ``\mathbb{Z}/12``.

## Results

Each degree is one entry with a status, the group, the time and the memory used. A stop at a limit happens at a check point, and the degrees after it are `not_computed`. `to_dict(r)` is canonical; `to_dict(r; run = true)` adds the cost, the configuration and the provenance. `identities = :sampled` (or `:all`) also checks the identities of the effective homology on a sample.

## Checks

``H_*(K(\mathbb{Z}/p, n);\, \mathbb{Z})`` is known from the work of Serre (``p = 2``) and Cartan (``p`` odd); the Poincaré series in the form of [McCleary2001](@cite) (Theorem 6.19) and [MosherTangora1968](@cite) (Chapter 9) are compared with the computed ranks in the tests, by code that shares nothing with the computation. A case the checker does not implement (``K(\mathbb{Z}, 1)`` at ``p = 2``) is skipped and listed, never approximated. See [Validation](@ref guide-validation).

## Saved data

Computing the differentials of ``K(G, n)`` is the expensive step of a tower that kills a torsion class, and the same ``K(G, n)`` comes back in many runs. Teocalli can store the computed differentials and load them in a later run, in the same process or another:

```julia
cfg = ExecutionConfig(; saved_em_data = true, store_verify = :sampled)
em_homology(Zmod(2), 3, 8; exec = cfg)
```

The data are kept in the store directory of the configuration (`cache_dir()` by default, size-limited; `store_mode = :readonly` refuses to write). An entry is keyed by the group, ``n``, the degree range, the encoding version and the Teocalli major and minor version. The file is a JSON header line and little-endian 64-bit integer arrays with a SHA-256 of the body; it does not use Julia's `Serialization`. On load the SHA-256 is checked and a sample of the entries is recomputed (`store_verify = :all` recomputes every entry, `:off` none); an entry that fails is deleted and the space is built from scratch. A result computed with saved data is identical to one computed without it.

Saved data are **off by default**: in the measurements, runs that load them were no faster than runs without them for the towers that kill ``\mathbb{Z}/m`` classes, so they are an option for a long series of related runs, not a default.

## In a batch

`em_homology` is a `Teocalli.Batch` job: `Job(ConstructorInput(:abelian_group, [r, m_1, …]), :em_homology; n = 2, maxdeg = 8)`. See [Many jobs and clusters](@ref guide-clusters).
