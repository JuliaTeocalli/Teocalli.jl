# [Conventions](@id guide-conventions)

```@meta
CurrentModule = Teocalli
```

This page fixes the notation, the way groups, statuses and results are written, the naming rules of the package, and the short list of abbreviations it uses. Every other page of the Guide assumes it.

## Notation

- **``K(G, n)``** is the Eilenberg–MacLane space with ``\pi_{n} = G`` and every other homotopy group zero. In code it is [`em_space`](@ref)`(G, n)`, and `em` always means Eilenberg–MacLane. Eilenberg–Moore is always written out in full.
- **``\Omega X``** is the loop space of ``X``, [`loop_space`](@ref)`(X)`. Homology of ``\Omega X`` is [`loop_homology`](@ref).
- **Homology** means integral homology ``H_{q}(X;\, \mathbb{Z})`` of a space, unreduced, so ``H_{0}`` of a connected space is ``\mathbb{Z}``. Degrees start at 0 and are given as `maxdeg`, the largest degree computed.
- **Homotopy groups** ``\pi_{n}`` are computed for ``n \ge 2`` of a connected space whose fundamental group is trivial or finite; `homotopy_groups(X, n)` returns degrees 2 through ``n``. The Whitehead tower of ``X`` has one stage ``X\langle k\rangle`` for each degree ``k``, which kills ``\pi_{2}, \dots, \pi_{k-1}``; see [Homotopy groups](@ref guide-homotopy).
- A simplicial set is *reduced* when it has one vertex. Constructions of spaces that are pointed use that vertex as the base point.

## Exported and public names

`using Teocalli` brings in the names a personal user calls most: the constructors of spaces, the invariants and their result types. Other documented names are *public* but not exported, because they would clash with names that other packages export (`wedge`, `product`, `quotient`), or because they are for configuration and output (`ExecutionConfig`, `ResourceBudget`, `to_dict`). Import them by name, as in `using Teocalli: wedge, product`, or write `Teocalli.wedge`. The Reference pages list every name, exported or public.

## Groups

Groups are typed values, never printed text. An [`AbelianGroup`](@ref) is a free rank and a list of invariant factors `d₁ ∣ d₂ ∣ … ∣ d_k`, all greater than 1.

```jldoctest conventions
julia> using Teocalli

julia> using Teocalli: to_dict

julia> G = AbelianGroup(1, [2, 4])
Z ⊕ Z/2 ⊕ Z/4

julia> G.free_rank, G.torsion
(1, [2, 4])

julia> string(G)
"Z + Z/2 + Z/4"
```

The display in a terminal writes direct sums with `⊕`. `string(G)` and `print(G)` use the ASCII form `Z + Z/2 + Z/4`, which is the one used in logs and data files. [`Zmod`](@ref)`(m)` is the cyclic group ``\mathbb{Z}/m``.

## Degrees, statuses and results

Every invariant that proceeds degree by degree returns one *result* object with one entry for each degree. A degree has a **status**:

| Status | Meaning |
|:--|:--|
| `computed` | The value is there, and every check that was asked for passed. |
| `over_budget` | The run reached its limit of `memory` or `time` (the entry's `limit`) at a check point. The degrees before it are kept; the degrees after it are `not_computed`. |
| `interrupted` | The run was cancelled (Ctrl-C or a signal) in or before this degree. |
| `overflow` | A coefficient exceeded the widest integer type the computation uses (see the note below). |
| `not_computed` | The degree was not reached, or cannot be computed for this input; the `reason` says which. |

A value is never guessed: a degree is either computed, or it says why it is not.

Besides the status, an entry carries its cost (seconds, peak memory) and the checks that ran. A result carries its **provenance**: the version of Teocalli, the version of Julia, and the machine (processor, memory, operating system). The `show` of a result is readable; [`to_dict`](@ref)`(result)` is its canonical form.

!!! note "Integer arithmetic"
    All coefficients use checked integer arithmetic. An overflow is never silent and never wraps around: it is an error, or the status `overflow` for that entry while the other entries go on.

### Canonical output

`to_dict(result)` returns a `Dict{String,Any}` of strings, numbers, arrays and dictionaries. It contains the values and the checks, and none of the cost or the machine, so it is the same on every machine, for any number of workers, and whether or not a run was interrupted and continued. `to_dict(result; run = true)` adds the cost, the configuration and the provenance of the run. Identical inputs give identical dictionaries, and every schema it writes is versioned (`"schema": "teocalli-…/1"`).

```jldoctest conventions
julia> r = homotopy_groups(sphere(2), 3; verbose = false);

julia> d = to_dict(r);

julia> d["degrees"]["3"]["status"]
"computed"
```

## Common keywords

The common call takes a space and a degree and needs no keyword: `homotopy_groups(sphere(2), 6)`. Two keywords mean the same everywhere:

- `verbose` (default `true`) prints a progress line to the standard error stream while a long computation runs. `verbose = false` silences it.
- `identities` asks that the identities of every reduction the computation uses (``fg = 1``, ``gf + dh + hd = 1``, ``fh = hg = hh = 0``) be checked on a sample of generators, or on all of them. The default checks nothing and costs nothing; see [Validation](@ref guide-validation).

Everything about resources and performance goes in one optional keyword, `exec`, an [`ExecutionConfig`](@ref). A personal computer never needs it; see [Limits, interrupts and long runs](@ref guide-limits).

## Naming rules

- Functions and keywords are in `snake_case`, types in `CamelCase`. A function that mutates its argument ends in `!`. A predicate starts with `is_` or `has_`. There is no `get_`.
- Names are whole words. The only abbreviations are the ones in the list below.
- One name for one thing: there are no aliases.
- A function that builds a space is named for the space (`sphere`, `moore_space`, `complex_projective_space`).

## Abbreviations

| Abbreviation | Meaning | Where |
|:--|:--|:--|
| `em` | Eilenberg–MacLane | `em_space`, `em_homology`, `EMHomologyResult` |
| `pi1` | the fundamental group ``\pi_{1}`` | the `pi1` field of a result, `Pi1` |
| `maxdeg` | the largest degree to compute | every invariant |
| `exec` | the execution configuration | every invariant |

See [Reference: conventions](@ref ref-conventions) for the types behind these words.
