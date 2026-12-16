# Cichon epsilon-premap
Candidate counterexample to Cichon Problem 16 and Lewis Question 13. Research in progress; not a certified solution.

## Current formalization
* Universal split-interval family, amalgamation, cofinal inverse-limit homeomorphisms, compactness, connectedness and real-function normalization have passed Lean separately (see workflow runs 7 and 11).
* Scalar approximation uses bounded Tietze extension to repair a map on an embedded interval into a split map, followed by approximation in the countable dense family.
* `Cichon/Final.lean` assembles an unconditional existence theorem, and `Cichon/Consequences.lean` states the weaker likeness property and excludes hereditary nesting.
* These final declarations are **pending successful kernel checking**. Do not treat source code, finite tests or separately compiled lemmas as a certified counterexample. An independent check of the exact literature statement and a fully formalized bridge to a specific construction of the pseudo-arc are also desirable before publication.

Classical proof: Proof_R45.md. Earlier audit: AUDIT_R45.md.
Lean / Mathlib: v4.34.1.

## Reproduce
```sh
lake update
lake exe cache get
lake build
python3 tests/verify_pl.py
bash scripts/check_release.sh
```
The release gate requires both final declarations and checks the transitive kernel axioms against the standard Lean allowlist. It must not be bypassed.
