# Split-interval epsilon-premap continuum

Research draft on a candidate counterexample to Cichoń–Krupski–Omiljanowski Problem 16 and Lewis Question 13.

**Status (R57):** The core proof and both exact-statement checks passed. See [R57 certification](CERTIFICATION_R57.md) for the pinned proof revision, both CI runs, and the distinction between the literal upstream Lewis statement and the strict-diameter formulation of Cichoń–Krupski–Omiljanowski Problem 16. Independent mathematical and priority review remain open.

For a clean, pinned replay and the key mathematical review questions, start with the [R58 review packet](REVIEW_R58.md).

## Manuscript and verification
- [Review manuscript](MANUSCRIPT_R51.md) — full classical candidate proof and bounded Tietze variant.
- [Statement and literature audit](PUBLICATION_AUDIT_R51.md) — original questions, related literature, limitations.
- [Formal proof](Cichon/Final.lean) — intended unconditional existence result.
- [Consequences](Cichon/Consequences.lean) — likeness and non-nesting.
- [Publication bridge](Cichon/PublicationBridge.lean) — metric/topological target and diameter conversions.
- [Upstream adapter](upstream/LewisAdapter.lean) — verified against the pinned Topology by Example declaration, in its separate toolchain.

## R56 manuscript and review preparation
- [LaTeX source for the core-verified review manuscript](paper/manuscript.tex)
- [Revised manuscript](MANUSCRIPT_R56.md) — inductive normalization, Tietze repair and direct indecomposability check.
- [Review targets and release requirements](REVIEW_TARGETS_R56.md).
- The R52 proof code is now certified at the pinned 4.34.1 toolchain. R57 completes the separate upstream adapter; the earlier R53 result is retained as historical evidence.

## R52 review and exact statement checks
- [Adversarial review record](REVIEW_R52.md) — proof obligations and external falsification prompts.
- [Unsent review invitation](REVIEW_REQUEST.md) — clearly labeled candidate result.
- [Pinned upstream integration](upstream/UPSTREAM.md) — checks the original Lewis declaration using the upstream pseudo-arc, with a separate workflow.
- PublicationBridge now includes the literal strict-diameter Cichon characterization.

## Reproduce
Lean/Mathlib v4.34.1.
```sh
lake update
lake exe cache get
lake build
python3 tests/verify_pl.py
bash scripts/check_release.sh
```
The release script checks both unconditional existence results and publication bridge dependencies against the standard kernel axiom allowlist. It must not be bypassed. The code and manuscript still need independent mathematical review and priority verification. AI assistance was used extensively to develop the argument and Lean code; the human author must review and confirm authorship/disclosure before submission.
