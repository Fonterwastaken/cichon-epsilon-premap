# Split-interval epsilon-premap continuum

Research draft on a candidate counterexample to Cichoń–Krupski–Omiljanowski Problem 16 and Lewis Question 13.

**Status:** Not yet certified as a complete solution. The most recent completed core run (17) confirmed the universal inverse-system construction, scalar normalization on an interval, the Tietze repair and exact coordinate transport, but stopped in Scalar.lean. Run 20 checks a patch using the explicit countable-product metric and compact uniform-continuity API. Check the actual latest Actions result, not this status note.

## Manuscript and verification
- [Review manuscript](MANUSCRIPT_R51.md) — full classical candidate proof and bounded Tietze variant.
- [Statement and literature audit](PUBLICATION_AUDIT_R51.md) — original questions, related literature, limitations.
- [Formal proof](Cichon/Final.lean) — intended unconditional existence result.
- [Consequences](Cichon/Consequences.lean) — likeness and non-nesting.
- [Publication bridge](Cichon/PublicationBridge.lean) — metric/topological target and diameter conversions.
- [Upstream adapter](upstream/LewisAdapter.lean) — uncompiled draft targeting the exact Topology by Example declaration; its toolchain differs.

## R56 manuscript and review preparation
- [Revised manuscript](MANUSCRIPT_R56.md) — inductive normalization, Tietze repair and direct indecomposability check.
- [Review targets and release requirements](REVIEW_TARGETS_R56.md).
- Certification remains on the same R52 proof code; this documentation-only update does not restart queued/running proof jobs.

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
