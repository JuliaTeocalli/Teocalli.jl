# [Validation](@id guide-validation)

```@meta
CurrentModule = Teocalli
```

Teocalli computes every value; it never returns a number from a table or by appeal to a theorem. Theorems and published values are used to check the computation, in the tests. This page says what each kind of value is checked against.

## How correctness is established

A value from Teocalli is trusted on four independent grounds, each described below:

1. **Algebraic identities** of every reduction the computation uses (checked in the tests, and on request in production runs).
2. **Theorems and published values**, compared in the tests by code that does not share the computation.
3. **Independent routes** inside the package that must agree.
4. **Agreement with Kenzo**, the program Teocalli implements, on every input where Kenzo finishes.

All arithmetic is exact. Linear algebra starts in `Int` and moves to `Int128` and then `BigInt` on overflow; an overflow is never silent, and a result records the coefficient type it used.

## Identities of every reduction

Everything that Teocalli computes rests on *reductions* and *equivalences* of chain complexes. A reduction with maps ``f``, ``g`` and homotopy ``h`` satisfies ``fg = 1``, ``gf + dh + hd = 1`` and ``fh = hg = hh = 0``. Every reduction the package builds has a test that asserts these identities. A production run can ask for the same checks on the reductions it uses: `identities = :sampled` checks a sample of generators, `:all` every generator the computation reaches, and the verdict is recorded in the result. The checks change no value.

## Theorems

| Value | Checked against |
|:--|:--|
| ``H_*(X)`` of spheres, projective spaces, Moore spaces, products, wedges, suspensions | the known groups (Hatcher), by the Künneth formula for products and the suspension isomorphism |
| ``\pi_{n}(S^{k})``, ``\pi_{n}(\mathbb{CP}^{2})``, ``\pi_{n}`` of a Moore space, small degrees | the known groups, and Toda's tables [Toda1962](@cite) |
| ``\pi_{n}(X)`` for finite ``\pi_{1}`` | ``\pi_{n}`` of the universal cover; the cover of ``\mathbb{RP}^{n}`` is ``S^{n}``; Lefschetz numbers and traces of the deck group on the cover ([`deck_action_check`](@ref)) |
| ``H_*(K(\mathbb{Z}/p, n))`` | the Poincaré series of Serre and Cartan, by code that shares nothing with the computation |
| ``H_*(\Omega X)`` | the known homology of ``\Omega S^{n}`` and ``\Omega\mathbb{CP}^{2}``, and the Eilenberg–Moore pages assembling to it |
| Serre pages | ``E^{2}`` by the universal coefficient theorem, the bookkeeping of ranks and orders, ``E^{\infty}`` assembling to ``H_*(E)``, and for the path–loop fibration ``E^{\infty} = \mathbb{Z}`` at (0, 0) only |

## Independent routes inside the package

A value is also checked by a second route that shares as little as possible with the first.

- **The two routes of a tower.** `route = :product` (one stage per degree) and `route = :summand` (one stage per cyclic summand) give the same groups.
- **Structural and direct effective homology.** A finite space built from pieces has its homology from the effective homology of its pieces and from its own chain complex.
- **Cover and wedge.** ``\pi_{n}`` of a 2-complex with finite ``\pi_{1}`` through its universal cover and through the wedge of two-spheres it is equivalent to.
- **Homology of a tower stage against homotopy groups.** The homology of a stage, computed by the Serre pages of its fibration, equals the homology the tower reports for it.
- **Worker counts.** The canonical output is identical for one worker and for several, and with and without saved data.
- **Coset tables.** A certificate checker, which shares no code with the enumerator, verifies every coset table.

## Agreement with Kenzo

Teocalli was cross-checked against Kenzo (fork [miguelmarco/kenzo](https://github.com/miguelmarco/kenzo), commit 7fc399c), running both programs on the same inputs and comparing every group, rank and differential they both compute:

| Area | Compared |
|:--|:--|
| Chain complexes, reductions, perturbation | homology of the reference complexes |
| Simplicial sets, products, ``K(\pi, n)`` | homology, degree by degree |
| Whitehead tower and ``\pi_n`` | the groups of every stage Kenzo reaches |
| Loop spaces, Eilenberg–Moore and Serre pages | ``E^r``, ranks of ``d^r``, ``E^{\infty}``, where Kenzo runs |
| Suspensions, pushouts, Moore spaces | homology and ``\pi_n`` |

The reference data and the comparison harness are not part of this repository. The page [Correspondence with Kenzo](@ref) lists, for each Teocalli function, the Kenzo function and the file and line it follows.

## How the package is tested

A test is a small program that runs part of Teocalli on an input whose answer is known, and fails if the answer differs. The suite is rerun automatically on every change, so an error introduced later is caught at once. The kinds of test below differ in where the "known answer" comes from and in what kind of error they can catch.

**Examples with known answers.** The bulk of the suite: homology of spheres, projective spaces and Moore spaces, ``\pi_n`` of spheres in low degrees, the identities of every reduction, and inputs the computation must refuse. They are grouped into 25 independent groups and run on every change, on Linux and Windows with three versions of Julia and on macOS with Julia 1.12. A bug that appears only on one operating system or one version of Julia shows up here.

**Examples in the documentation.** Every example on these pages that shows its output is run when the documentation is built, and its printed output is compared with the text. An example shown here with its output is therefore an actual output of the current version.

**Random inputs with a known property (property-based testing).** Instead of fixed examples, a generator draws random inputs for which a statement must hold: a random chain complex built to have prescribed homology, a random reduction (which must satisfy its identities), a random filtered complex (on which the perturbation lemma must give a reduction), random small simplicial sets (on which the Eilenberg–Zilber reduction must hold). A failure is automatically shrunk to a smallest input that still fails; once its cause is fixed, that input is added to the suite as an explicit test, which is rerun on every change. This is the software analogue of testing a conjecture on many random cases: it finds inputs nobody thought to write down. Uses [Supposition.jl](https://github.com/Seelengrab/Supposition.jl); a fixed sample runs on every change, a fresh random sample every week.

**Invariance under relabelling and subdivision (metamorphic testing).** For many inputs the answer is unknown, but it must not change under an operation that preserves the homotopy type. Teocalli relabels the vertices of a simplicial complex, and subdivides it once, and checks that every invariant is unchanged. This catches errors that depend on the presentation of a space rather than on the space.

**Independence from how the computation is run.** The same computation is repeated with 1 and 8 parallel workers, with the default and the cluster configuration, with saved intermediate data on and off, and interrupted and resumed. The results must agree bit for bit. This guards against errors in the machinery around the mathematics: parallelism, caching, restarting.

**Testing the tests (mutation testing).** A test suite can pass because the code is right or because the tests check too little. To measure this, small deliberate errors are inserted into the source one at a time (a sign flipped, an index shifted, a case dropped), and the suite is run on each altered version. The share of altered versions the suite rejects is the mutation score; the last measurement was 84 %. Each surviving error was examined, and tests were added where it pointed to a gap.

**Comparison with Kenzo.** See above. This runs outside the repository, before each release.

**Cluster behaviour in simulation.** The parts that run batch jobs on a cluster are tested against a real scheduler (Slurm) running in a container, with memory limits and interruptions. What this cannot test is listed in [Many jobs and clusters](@ref guide-clusters).

At 0.1.0, the invariance and run-independence checks used reduced inputs (90 runs, 0 mismatches). The full runs and a new mutation measurement are planned for a later release.

## Single-route values

A value that only one route computes must not be mistaken for a checked one. Outside the cases in the tables above, a value has no second route inside the package. This holds in particular for:

- the groups ``\pi_{n}`` of a space with finite ``\pi_{1}`` whose universal cover is too large for the wedge route or for a comparison with a known space;
- the homology of ``K(G, n)`` in degrees above those the Poincaré series cover;
- Eilenberg–Moore and Serre pages of spaces whose pages have no independent description.

A value outside the tables above and outside the Kenzo comparison should be treated as single-route.
