<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img alt="Teocalli.jl: Effective homology and homotopy groups in Julia" src="assets/banner-light.svg" width="100%">
  </picture>
</p>

[![Stable docs](https://img.shields.io/badge/docs-stable-blue.svg)](https://juliateocalli.github.io/Teocalli.jl/stable/)
[![Dev docs](https://img.shields.io/badge/docs-dev-blue.svg)](https://juliateocalli.github.io/Teocalli.jl/dev/)
[![Coverage](https://codecov.io/gh/JuliaTeocalli/Teocalli.jl/branch/main/graph/badge.svg)](https://app.codecov.io/gh/JuliaTeocalli/Teocalli.jl)

Teocalli is a Julia port of [Kenzo](https://github.com/miguelmarco/kenzo), and its results agree with Kenzo's wherever both run.

Given a finite simplicial set or a triangulation, Teocalli computes

- the homotopy groups $\pi_n$, by the Whitehead tower, for simply connected spaces and for spaces with finite fundamental group (through the universal cover);
- the homology of spaces and of their loop spaces, and of Eilenberg–MacLane spaces K(G, n);
- the pages of the Serre and Eilenberg–Moore spectral sequences;
- on spaces built from spheres, Moore spaces, projective spaces and facet lists by suspension, wedge, product, mapping cone, pushout, quotient and skeleton.

Groups are typed values, coefficients use checked integer arithmetic, results carry their provenance, and a run that reaches its memory or time limit stops cleanly and says so. The same package runs on a personal computer with no setup, and on a cluster through optional arguments and `Teocalli.Batch`.

## Installation

Teocalli needs Julia 1.12 or later.

```julia
using Pkg
Pkg.add("Teocalli")
```

Until Teocalli is in the General registry, install it from its repository:

```julia
Pkg.add(url = "https://github.com/JuliaTeocalli/Teocalli.jl")
```

## Example

```julia
using Teocalli

result = homotopy_groups(sphere(3), 4)
for k in 2:4
    println("π_", k, "(S³) = ", homotopy_group(result, k))
end
# π_2(S³) = 0
# π_3(S³) = Z
# π_4(S³) = Z/2
```

A triangulation works the same way: `homotopy_groups([[1,2,3], [1,2,4], [1,3,4], [2,3,4]], 4)` is the 2-sphere given as the boundary of a tetrahedron.

## Documentation

- **[Stable](https://juliateocalli.github.io/Teocalli.jl/stable/)**: the manual for the latest tagged release.
- **[Dev](https://juliateocalli.github.io/Teocalli.jl/dev/)**: the manual for `main`.

The manual has a guide for each task, a reference of every public name, and the internals. [CONTRIBUTING.md](CONTRIBUTING.md) says how to add to it.

## How to cite

If you use Teocalli, please cite it (see [CITATION.cff](CITATION.cff)) and also cite Kenzo, whose algorithms it implements:

> X. Dousson, J. Rubio, F. Sergeraert and Y. Siret, *The Kenzo program*, Institut Fourier, Grenoble, 1999.
>
> J. Rubio and F. Sergeraert, *Constructive algebraic topology*, Bull. Sci. Math. 126 (2002), 389–412.

## Licence

GPL-3.0-or-later; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Kenzo is © 2008 Francis Sergeraert, GPL-3.0-or-later.
