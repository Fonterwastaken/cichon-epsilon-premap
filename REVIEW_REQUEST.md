# Suggested request for independent mathematical review (not sent)

> Historical planning note. Its pending Lean status and draft wording are superseded by the [R58 review packet](REVIEW_R58.md) and [successful R57 CI](CERTIFICATION_R57.md). External review, priority, and submission remain pending.

Subject: Request for critical review of a candidate counterexample to the epsilon-premap characterization of the pseudo-arc

Dear colleague,

I am seeking a critical review of a candidate negative answer to Question 13 in Lewis's chapter of Open Problems in Topology II (2007) and Problem 16 in Cichoń–Krupski–Omiljanowski (2008).

The proposed construction is a countable inverse limit of split continuous self-maps of the interval. It retains an embedded arc, yet the construction is intended to admit arbitrarily small surjections onto every nondegenerate continuous image, even by precomposition of the original surjection with a self-homeomorphism.

The key steps are exact amalgamation of split maps, a cofinal back-and-forth argument, and a scalar normalization lemma on an embedded interval. I would particularly value attempts to find a counterexample to the normalization lemma, a failure of the inverse-limit approximation, or earlier literature establishing the same result.

Manuscript: https://github.com/Fonterwastaken/cichon-epsilon-premap/blob/main/MANUSCRIPT_R51.md
Review questions: https://github.com/Fonterwastaken/cichon-epsilon-premap/blob/main/REVIEW_R52.md
Lean verification: https://github.com/Fonterwastaken/cichon-epsilon-premap/actions

The complete formal certificate and independent priority check are not yet established. Extensive AI assistance was used in developing the argument and Lean code. I am sharing this as a candidate for scrutiny, not a claim of a refereed result.

Thank you for considering it.
