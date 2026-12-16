# R45 audit and release status

Date: 16 December 2026.

## Mathematical checks

- Split maps: sections are continuous embeddings; all orientations allowed; composition retains a section. Four path pieces agree at the three joining points, including degenerate returns; both new coordinate maps have explicit full branches.
- Countable closure: any two elements occur in a common finite stage; countably many witnesses are added; density is relative to the split-map subspace, not all continuous surjections.
- Universal schedule: each demand `(i,k)` has stage `Nat.pair i k` ≥ i, and `unpair` recovers the demand. Indices strictly increase in back-and-forth.
- Inverse limit: compactness and connectedness from nested finite-constraint subspaces; coherent sections are chosen once; projection control includes the tail; no stationarity assumption.
- Normalization: reversed orientation, endpoint minimum, repeated minima, interior extrema, flat pieces, arbitrarily many oscillations, and M=1 all handled. The last minimum is essential. The compact tail minimum is strictly above the initial minimum; fixing H before increasing m avoids a circular error estimate.
- Approximation: transport the entire branch by the coherent sections; patch at equal endpoints; density only used after constructing a genuine split map.
- Conclusion: no restriction on q beyond continuous surjectivity onto a nondegenerate metric continuum. Use ε/2 to ensure strict diameter inequality even after taking a supremum.
- Pseudo-arc exclusion: use an embedded nondegenerate interval. The exact upstream predicate uses metrizable topological targets; choosing a compatible metric is mathematically legitimate but needs a formal bridge.

No specific mathematical error in the R44/R45 classical argument was identified in this in-house audit. This is not a referee report or a certification of originality.

## Lean dependency status (all code UNCOMPILED locally)

| Module | Scope | Remaining |
|---|---|---|
| `Core.lean` | Abstract terminal estimate, coordinate control/transport reduction | Compilation; discharge its existence premises |
| `Universal.lean` | Recursively scheduled universal system in a monoid | Compilation; instantiate with interval class |
| `Closure.lean` | Countable closure with amalgamation witnesses | Compilation |
| `Split.lean` | Split-map monoid, dense seed, submonoid closure | Compilation; interval-specific amalgamation |
| `Inverse.lean` | Cofinal extension, pointwise inverse identities, continuity and homeomorphism from a compatible zigzag | Compilation; choose zigzag data from E, actual inverse limit topology and sections |
| `Ramps.lean` | Ramp bounds and strip estimate | Compilation; existence of ordered levels and cuts, gluing and uniform approximation |
| `Target.lean` | Explicit existential target definition | Unconditional theorem absent; upstream bridge absent |

The build is not reported as passing. In this execution environment `lean`/`lake` are absent; network access to github.com fails DNS. The GitHub connector can inspect existing repositories, but exposes no repository-creation operation; no dedicated Cichon repository was found in the accessible repository listing. No files have been pushed. The finite Python tests were actually executed and are not a substitute for kernel verification.

## Release gate

`complete-proof` is deliberately red until `CichonR45.counterexample` exists with exactly the type `CichonR45.Counterexample` and `#print axioms` confirms only standard Lean axioms. The gate must not be bypassed by adding a new axiom, weakening the type, or disabling the workflow. Final publication still requires the exact Topology by Example negation (or equivalent audited statement) and independent mathematical review. No priority claim is made.
