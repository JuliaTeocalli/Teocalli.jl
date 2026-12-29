# Contributing to Teocalli.jl

Thank you for helping. This page says how the repository and the manual are organized, and what a change needs.

## Branches and documentation

There are two branches. `dev` is the development branch: changes, Dependabot's included, come as pull requests against `dev`. `main` holds the released code and is the default branch.

- **dev docs** are built from `dev` and published at <https://juliateocalli.github.io/Teocalli.jl/dev/>.
- **stable docs** are built from `main` and published at <https://juliateocalli.github.io/Teocalli.jl/stable/>.

A release is a pull request from `dev` to `main`, followed by a registration from `main` (`@JuliaRegistrator register`). Pull-request and tag builds are not deployed.

## Running the tests

```
julia --project=test -e 'using Pkg; Pkg.instantiate()'
julia --project=test -t 4 test/runtests.jl                          # every group, each in a process of its own
TEOCALLI_TEST_GROUP=2 julia --project=test -t 4 test/runtests.jl     # one group; the groups are independent
```

The fast suite is unit tests and theorem checks; it needs nothing outside the repository. Build and test at Julia's default optimization level. Property tests ([Supposition.jl](https://github.com/seelengrab/Supposition.jl)) draw one example of each property from a fixed seed in the fast suite; `TEOCALLI_PROPERTY_EXAMPLES=1000 julia --project=test -t 2 test/run_properties.jl` draws more, and a counterexample is recorded in `test/SuppositionDB/`. That folder is git-ignored, so that test runs leave no untracked files, and it is not committed: a stored entry is a record of the generator's random choices, not the example itself, and once a generator changes it replays a different input. To keep a counterexample, fix its cause and add the example, as the log prints it, as an explicit `@test` beside its property (for example the first test in `test/properties_spaces.jl`); the fast suite then checks it on every run. To reproduce a failing weekly run, rerun with the seed its log prints (`TEOCALLI_PROPERTY_SEED`), or download its `supposition-counterexamples` artifact into `test/SuppositionDB/`.

## Building the manual

```
julia --project=docs -e 'using Pkg; Pkg.instantiate()'
julia --project=docs docs/make.jl            # builds the site in docs/build, runs the doctests
julia --project=docs docs/doctest.jl         # the doctests only
```

The build fails on a doctest that fails, a public name with no docstring in the manual, a broken cross-reference, and a file of `src/` that is on no Internals page. Fix those, do not silence them.

The page tree is defined once, in `docs/make.jl`.

## Adding something

**A new invariant** needs these and nothing else:

1. **A docstring** on every exported name: a one-line summary, what it computes, the method and its reference (a paper or book), and an example as a `jldoctest` block. If the function follows a published algorithm, cite it in the docstring.
2. **A Guide page** in `docs/src/guide/`, a walk-through with examples as `jldoctest` blocks. Add the page to `GUIDE` in `docs/make.jl`.
3. **A Reference page** in `docs/src/reference/`, with the names grouped by task in `@docs` blocks. Add it to `REFERENCE` in `docs/make.jl`.
4. **A changelog line** under the next version in `CHANGELOG.md`, describing the feature.

**A new file in `src/`** goes on one Internals page: add it to a family in `FAMILIES` in `docs/make.jl`, or start a family.

**A reference** goes in `docs/src/refs.bib` and is cited with `[Key](@cite)`.

## Conventions

- Functions and keywords are `snake_case`, types `CamelCase`, mutating functions end in `!`, predicates start with `is_` or `has_`, there is no `get_`. Names are whole words; the only abbreviations are the ones listed on the Conventions page of the manual.
- Coefficients use checked integer arithmetic. An overflow is an error, never a wraparound.
- Every reduction gets a test that asserts $fg = 1$, $gf + dh + hd = 1$ and $fh = hg = hh = 0$.
- Results are typed values with a status for each degree, a readable `show` and a canonical `to_dict`. Output never depends on the number of workers.
- Examples in docs print no timings, memory figures or machine-dependent values.

## Licence

Contributions are under GPL-3.0-or-later, as the rest of the package.
