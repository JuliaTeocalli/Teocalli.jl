# Teocalli.jl

```@meta
CurrentModule = Teocalli
```

Teocalli is a Julia port of Kenzo, and its results agree with Kenzo's wherever both run.

Given a finite simplicial set, or a triangulation, Teocalli computes its homotopy groups, the homology of its loop spaces and of Eilenberg–MacLane spaces, and the pages of the spectral sequences that connect them. You build a space, then ask for an invariant. The method is effective homology (Sergeraert; Rubio and Sergeraert [RubioSergeraert2002](@cite)).

```@eval
import Markdown, Teocalli
Markdown.parse("This manual is for Teocalli version **$(pkgversion(Teocalli))**.")
```

## What Teocalli computes

| Task | Call | Guide | Reference |
|:--|:--|:--|:--|
| Build a space | [`sphere`](@ref), [`moore_space`](@ref), [`complex_projective_space`](@ref), [`real_projective_space`](@ref), [`quaternionic_projective_space`](@ref), [`facet_space`](@ref) | [Spaces and constructions](@ref guide-spaces) | [Reference](@ref ref-spaces) |
| Combine spaces | [`suspension`](@ref), [`wedge`](@ref), [`product`](@ref), [`cofiber`](@ref), [`quotient`](@ref), [`skeleton`](@ref), [`pushout`](@ref) | [Constructions](@ref guide-constructions) | [Reference](@ref ref-spaces) |
| Homology of a space | [`space_homology`](@ref) | [Spaces and constructions](@ref guide-spaces) | [Reference](@ref ref-spaces) |
| Homotopy groups ``\pi_{n}`` | [`homotopy_groups`](@ref) | [Homotopy groups](@ref guide-homotopy) | [Reference](@ref ref-homotopy) |
| Universal covers, ``\pi_{n}`` for finite ``\pi_{1}`` | [`universal_cover`](@ref) | [Finite fundamental group](@ref guide-covers) | [Reference](@ref ref-homotopy) |
| Homology of ``K(G, n)`` | [`em_homology`](@ref), [`em_space`](@ref) | [Homology of Eilenberg–MacLane spaces](@ref guide-em) | [Reference](@ref ref-em) |
| Homology of ``\Omega X`` | [`loop_homology`](@ref), [`loop_space`](@ref) | [Loop spaces](@ref guide-loops) | [Reference](@ref ref-loops) |
| Eilenberg–Moore pages | [`eilenberg_moore_pages`](@ref) | [Loop spaces](@ref guide-loops) | [Reference](@ref ref-loops) |
| Serre pages | [`serre_pages`](@ref), [`path_loop_fibration`](@ref), [`tower_fibration`](@ref) | [Serre pages](@ref guide-serre) | [Reference](@ref ref-serre) |
| Limits and long runs | [`ExecutionConfig`](@ref), [`ResourceBudget`](@ref) | [Limits, interrupts and long runs](@ref guide-limits) | [Reference](@ref ref-limits) |
| Many jobs, clusters | `Teocalli.Batch` | [Many jobs and clusters](@ref guide-clusters) | [Reference](@ref ref-clusters) |

## Installation

Teocalli needs Julia 1.12 or later. Its dependencies (Nemo, which brings FLINT, JSON3, Scratch and PrecompileTools) are installed with it.

```julia
using Pkg
Pkg.add("Teocalli")
```

Until Teocalli is in the General registry, install it from its repository, <https://github.com/JuliaTeocalli/Teocalli.jl>:

```julia
Pkg.add(url = "https://github.com/JuliaTeocalli/Teocalli.jl")
```

The first `using Teocalli` precompiles the package, which takes a minute or two. The first computation in a session also compiles, so the first result of a session is slower than the next ones; the [Limits](@ref guide-limits) page says what to expect.

## Quick start

The homotopy groups of the 3-sphere, from ``\pi_{2}`` to ``\pi_{4}``:

```jldoctest quickstart
julia> using Teocalli

julia> result = homotopy_groups(sphere(3), 4; verbose = false);

julia> [homotopy_group(result, k) for k in 2:4]
3-element Vector{AbelianGroup}:
 0
 Z
 Z/2
```

A group is a typed value ([`AbelianGroup`](@ref)), printed as a direct sum of cyclic groups: `Z ⊕ Z/2`. Each degree also carries a status, its cost and the checks that ran; see [Conventions](@ref guide-conventions).

## How the manual is organized

- The **Guide** has one page for each task, with examples that run when the manual is built. Start with [Conventions](@ref guide-conventions), then the page for what you want to compute.
- The **Reference** lists every public name, one page for each Guide topic, grouped by task.
- **Internals** is for readers of the source: the architecture, one page for each family of algorithms, and a table that relates each ported function to the program it follows.
- The **Bibliography** lists the books and papers the methods come from, **Version history** lists what changed in each release, and [The name](@ref the-name) explains the name.

## How to cite

If you use Teocalli, please cite it and also cite Kenzo, whose algorithms it implements. The metadata of Teocalli is in `CITATION.cff` at the root of the repository. The program Kenzo is [DoussonRubioSergeraertSiret1999](@cite); the method is described in [RubioSergeraert2002](@cite), [Sergeraert1994](@cite) and [RomeroRubioSergeraert2006](@cite).

## [Known limitations](@id known-limitations)

- **Deep folds of wedges and products.** `wedge(X, Y)` and `product(X, Y)` build one space from two. A wedge or a product built by folding the two-argument form many times (`foldl(∨, many_spaces)`) makes a space whose Julia type grows with the number of folds, and the first computation on it spends minutes compiling, which no time limit reaches. Use `wedge(X...)` and `product(X...)`, which build a balanced tree. See [Constructions](@ref guide-constructions).
- **Memory is the usual limit.** A degree that does not fit in the memory or time you give it is reported as `over_budget`, with the reason; nothing is returned by guess. See [Limits, interrupts and long runs](@ref guide-limits).
- **Infinite fundamental group.** The higher homotopy groups of a space whose ``\pi_{1}`` is infinite or not known to be finite are reported as not computed, with the reason. See [Finite fundamental group](@ref guide-covers).
- **Cluster use is tested in simulation.** The Slurm backend is tested against a mock scheduler and a single-node Slurm; behaviour on your cluster's partitions and file systems is not covered. See [Many jobs and clusters](@ref guide-clusters).
