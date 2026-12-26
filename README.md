# Split-interval epsilon-premap continuum

Research draft on a candidate counterexample to Cichoń–Krupski–Omiljanowski Problem 16 and Lewis Question 13.

**Status:** The complete core proof and all seven release-gate declarations passed Lean 4.34.1, [Actions run 22](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/49749664164). See [CERTIFICATION_R53.md](CERTIFICATION_R53.md) for the exact revision and log evidence. The separate integration with the literal upstream declaration (Lean 4.37 RC) and independent mathematical/priority review remain pending.

## Manuscript and verification
- [Review manuscript](MANUSCRIPT_R51.md) — full classical candidate proof and bounded Tietze variant.
- [Statement and literature audit](PUBLICATION_AUDIT_R51.md) — original questions, related literature, limitations.
- [Formal proof](Cichon/Final.lean) — intended unconditional existence result.
- [Consequences](Cichon/Consequences.lean) — likeness and non-nesting.
- [Publication bridge](Cichon/PublicationBridge.lean) — metric/topological target and diameter conversions.
- [Upstream adapter](upstream/LewisAdapter.lean) — uncompiled draft targeting the exact Topology by Example declaration; its toolchain differs.

## R56 manuscript and review preparation
- [LaTeX source for the core-verified review manuscript](paper/manuscript.tex)
- [Revised manuscript](MANUSCRIPT_R56.md) — inductive normalization, Tietze repair and direct indecomposability check.
- [Review targets and release requirements](REVIEW_TARGETS_R56.md).
- The R52 proof code is now certified at the pinned 4.34.1 toolchain. The separate upstream adapter is being ported without changing the certified core code.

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

## Licensing

Original project software and verification code: [Apache-2.0](LICENSE). Original project-authored research text, diagrams, and documentation for which the project controls rights: [CC BY 4.0](CONTENT-LICENSE.md). Third-party works and imported material retain their own licenses and attribution; see [NOTICE](NOTICE). Licensing is not independent validation or a publication-status change.
