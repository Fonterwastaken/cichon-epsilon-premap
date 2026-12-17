# R57: exact-statement verification

Verified source: [`2b0ff86dc817281910c17292c86d53e534c1959e`](https://github.com/Fonterwastaken/cichon-epsilon-premap/commit/2b0ff86dc817281910c17292c86d53e534c1959e).

- [Core CI, Lean/Mathlib 4.34.1](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/50184074163): all seven release-gate declarations passed.
- [Exact-statement CI, Lean 4.37.0-rc1](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/50184074282): passed, including the upstream declaration `Opit2Ch18To37.LewisEpsilonPremapCharacterizesPseudoArc` and the strict-diameter formulation of Cichoń–Krupski–Omiljanowski Problem 16. The adapter uses the pinned upstream pseudo-arc. Both final negations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- Port fixes: marked `realFamily` noncomputable and used ordinary imports in the adapter. Neither fix changes the mathematical statements or proof argument.

## Scope for review

In the original [2008 paper](https://doi.org/10.1016/j.topol.2007.04.018), read Problem 16 with the nondegenerate-image convention in Fact 15; a singleton image cannot have arbitrarily small fibres for a nondegenerate domain. For each given surjection the construction supplies a self-homeomorphism. The uniform diameter bound uses half the requested tolerance, hence proves the strict bound even after taking a supremum. The constructed limit contains an embedded arc and is not asserted to be the stationary Knaster bucket-handle.

## Still open before submission

Independent scrutiny of the interpretation of the original problem, the split-map construction and its novelty relative to earlier work; confirmation of human authorship, responsibility and AI disclosure. Machine verification is not peer review or evidence of priority. No submission or external contact is made by this note.
