# Version history

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project follows [Semantic Versioning](https://semver.org/). Each release lists features, newest first. A new invariant adds one line here.

## Unreleased

### Changed
- The JSON dependency is now [JSON.jl](https://github.com/JuliaIO/JSON.jl) (`JSON = "1.14"`) in place of JSON3.jl, which is deprecated in the General registry. The canonical bytes of `canonical_json` are unchanged: its string escapes were compared with the previous serializer on every Unicode scalar value and are now pinned by a test.
- `Pi1.verify_certificate` reads a certificate with `JSON.parse`; it accepts a JSON string or an `AbstractDict` (a `Dict` or a `JSON.Object`). Parsed objects have string keys.

## 0.1.0

First release.

### Spaces and constructions
- Simplicial sets with their effective homology: spheres, Moore spaces, real, complex and quaternionic projective spaces, stunted projective spaces, Eilenberg–MacLane spaces, and spaces from facets, facet files and the format of Lutz's triangulation library.
- Suspension, wedge, product (n-ary), mapping cone, pushout, quotient and skeleton, each carrying the effective homology of its pieces.

### Invariants
- `homotopy_groups`: π_n of a simply connected space by the Whitehead tower, with the groups, the homology of each stage and optional identity checks.
- The fundamental-group gate (`Teocalli.Pi1`) and universal covers (`universal_cover`): π_n for finite π₁ through the cover or, for 2-complexes, through the wedge of two-spheres; deck transformations and `deck_action_check`.
- `space_homology`, `em_homology` (H_*(K(G, n); ℤ) for any finitely generated abelian group, with optional saved data), `loop_homology` and `loop_space`.
- `eilenberg_moore_pages` and `serre_pages` (path–loop fibrations and the stages of the Whitehead tower), with the checks that their pages assemble.

### Execution
- Typed abelian groups, checked integer arithmetic, canonical `to_dict` output and provenance in every result.
- Memory and time limits that stop a run at a check point and keep the finished degrees; interrupts; `ExecutionConfig` for a personal computer or, with `ExecutionConfig(:cluster)`, a scheduler's allocation.
- `Teocalli.Batch`: jobs, workers, passes and resume, with local and Slurm backends, tested in simulation.

### Documentation
- A manual with a guide for each task, a reference, the internals, and doctested examples.
