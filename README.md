<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img alt="Teocalli.jl: Effective homology and homotopy groups in Julia" src="assets/banner-light.svg" width="100%">
  </picture>
</p>

[![Stable docs](https://img.shields.io/badge/docs-stable-blue.svg)](https://juliateocalli.github.io/Teocalli.jl/stable/)
[![Dev docs](https://img.shields.io/badge/docs-dev-blue.svg)](https://juliateocalli.github.io/Teocalli.jl/dev/)
[![CI](https://github.com/JuliaTeocalli/Teocalli.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/JuliaTeocalli/Teocalli.jl/actions/workflows/CI.yml?query=branch%3Amain)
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

## Tests

```julia
using Pkg
Pkg.test("Teocalli")
```

runs the fast suite: unit tests, which check single functions on small inputs, and theorem checks, which assert known results (for example $\pi_4(S^3) = \mathbb{Z}/2$, or the identities $fg = 1$, $gf + dh + hd = 1$ of every reduction). It needs nothing outside the repository. The suite is split into 25 independent groups, each run in a process of its own; [CONTRIBUTING.md](CONTRIBUTING.md) says how to run one group, and how to run the property tests, which check an identity on many randomly generated spaces.

CI runs the suite on Linux, macOS and Windows with Julia 1.12, the current release and the next pre-release. Two files are skipped on Windows: `batch/slurm.jl`, because the Slurm backend is POSIX only, and `batch/resume_controller.jl`, because of an open issue with pipes. CI compiles the tests at `-O0` but loads the package image built at the default `-O2` (`--compiled-modules=existing`): Julia 1.12.7 builds `-O0` package images in which `try`/`catch` corrupts the exception stack. Run locally at the default level.

How the results were validated against Kenzo and SageMath is described in the manual, under [Validation](https://juliateocalli.github.io/Teocalli.jl/stable/guide/validation/).

## Documentation

The manual for the released version, built from `main`, is at **[juliateocalli.github.io/Teocalli.jl/stable](https://juliateocalli.github.io/Teocalli.jl/stable/)**; the manual for `dev`, the development branch, is at **[juliateocalli.github.io/Teocalli.jl/dev](https://juliateocalli.github.io/Teocalli.jl/dev/)**.

The manual has a guide for each task, a reference of every public name, and the internals. [CONTRIBUTING.md](CONTRIBUTING.md) says how to add to it.

## How to cite

If you use Teocalli, please cite it (see [CITATION.cff](CITATION.cff)) and also cite Kenzo, whose algorithms it implements:

> X. Dousson, J. Rubio, F. Sergeraert and Y. Siret, *The Kenzo program*, Institut Fourier, Grenoble, 1999.
>
> J. Rubio and F. Sergeraert, *Constructive algebraic topology*, Bull. Sci. Math. 126 (2002), 389–412.

## Licence

GPL-3.0-or-later; see [LICENSE](LICENSE) and [NOTICE](NOTICE). Kenzo is © 2008 Francis Sergeraert, GPL-3.0-or-later.
