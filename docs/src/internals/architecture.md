# Architecture

```@meta
CurrentModule = Teocalli
```

This page describes how Teocalli computes, for readers of the source. The method is *effective homology* [Sergeraert1994](@cite), [RubioSergeraert2002](@cite): a space is handled through chain complexes with enough structure that its homology can be computed even when the space itself is infinite.

## Reductions and equivalences

A **reduction** from a chain complex ``C`` to a chain complex ``D`` is a triple of maps ``(f, g, h)``, where ``f : C \to D`` and ``g : D \to C`` are chain maps and ``h : C \to C`` has degree ``+1``, with

```math
fg = 1, \qquad gf + dh + hd = 1, \qquad fh = hg = hh = 0.
```

Then ``D`` is a deformation retract of ``C`` and has the homology of ``C``. An **equivalence** between ``C`` and ``D`` is a pair of reductions from a common complex to each. A chain complex is *effective* when it has a reduction to a finite complex, which can be computed by elimination; its homology is then the homology of the finite complex. Reductions compose, and a reduction can be built from the pieces of a construction. The code for reductions is in the pages [Homology and reductions](@ref) and [Chain complexes and combinations](@ref).

Everything is lazy. A chain complex gives the differential of one generator at a time, as a sparse linear *combination* of generators with integer coefficients. Coefficients use checked integer arithmetic: a computation starts with machine integers and moves to wider integer types when a coefficient needs it, and an overflow is an error, never a wraparound.

## The basic perturbation lemma

If ``C = D \oplus \cdots`` is a chain complex with a reduction to ``D`` and the differential of ``C`` is changed by a small perturbation, the lemma produces a new differential on ``D`` and a new reduction, as a series that terminates on every generator. Twisted products, the cobar construction, and the total spaces of fibrations are built this way: a product with the untwisted differential has an easy reduction (Eilenberg–Zilber [EilenbergZilber1953](@cite)), and the twisting is a perturbation. See [Perturbation](@ref).

## Simplicial sets and effective homology

A simplicial set [May1967](@cite) is given by its generators in each dimension and the faces and degeneracies of each; many are infinite (a classifying space, a loop group), so they are evaluated lazily, with memo tables whose memory use is bounded by the [execution configuration](@ref guide-limits). Constructions of spaces (products, suspensions, pushouts, cones) pair the construction of simplicial sets with the matching construction of an equivalence between their chain complexes and effective ones. This pair is what a [`Space`](@ref) holds.

## The tower

[`homotopy_groups`](@ref) builds the Whitehead tower of a space one stage at a time. For a stage ``X\langle k\rangle`` with ``\pi_{k} = H_{k}(X\langle k\rangle)``, the next stage is the fibre of the map ``X\langle k\rangle \to K(\pi_{k}, k)``. The fibre is built as a twisted product over ``X\langle k\rangle``, and the perturbation lemma gives its effective homology from that of ``X\langle k\rangle`` and that of the Eilenberg–MacLane space. Each stage thus carries an effective homology, from which the homology of the next stage is computed. See [The Whitehead tower](@ref).

The homology of ``K(\mathbb{Z}/m, n)`` is itself computed by the same method, from the effective homology of a simplicial abelian group. A degree with a torsion group needs a stage for each cyclic summand when `route = :summand`, and one stage for all of them with `route = :product`.

## Execution

Every long loop calls a check point that tests the memory, the time and the cancellation flag, so that a run stops cleanly. Parallel regions split the generators of a degree among workers; each worker's output is merged in an order that does not depend on the worker count, which is why results are the same for any number of workers. See [Execution, limits and results](@ref).

## Source layout

| Folder | Holds |
|:--|:--|
| `src/Algebra/` | chain complexes, combinations, reductions and equivalences, perturbation, homology by elimination, cones, tensor products, bar and cobar constructions, filtered complexes and bicomplexes |
| `src/Simplicial/` | simplicial sets, Cartesian and twisted products, Eilenberg–MacLane and classifying spaces, loop spaces, suspensions, pushouts, the Whitehead stage |
| `src/Pi1/` | the fundamental group: presentations, the gate, coset enumeration |
| `src/Batch/` | the batch runner |
| `src/` | spaces and constructions, the invariants, execution and canonical output |

Every file of `src/` is on exactly one page of this section, and the build fails otherwise.
