# R50–R51: statement and literature audit (16 December 2026)

Status: candidate proof; full core Lean compilation and upstream adapter not yet certified. This note distinguishes mathematical relevance from publication priority.

## Problem statements

1. D. Cichoń, P. Krupski, K. Omiljanowski, *Monotone maps, the likeness relation and G-structures*, Topology and its Applications 155 (2008), 2031–2040, DOI 10.1016/j.topol.2007.04.018, Problem 16, p. 2036. https://doi.org/10.1016/j.topol.2007.04.018. The question concerns a nondegenerate continuum Y that is X-like for each of its nondegenerate continuous images X. Degenerate images must be excluded, as in Fact 15 and the motivating text. The proposed result gives arbitrarily small continuous surjections onto every such image. The uniform diameter bound at half tolerance is formalized separately in PublicationBridge.
2. W. Lewis, *Indecomposable continua*, in E. Pearl (ed.), *Open Problems in Topology II*, Elsevier, 2007, pp. 303–317, Question 13, p. 306. The accessible formal transcription is https://topologybyexample.com/lean/OpenProblems/Opit2Ch18To37.html#TopologyByExample.OpenProblems.Opit2Ch18To37.LewisEpsilonPremapCharacterizesPseudoArc. This stronger question asks for a self-homeomorphism h of the domain, such that the given onto map q composed with h has small fibers. The exact upstream declaration uses metrizable topological targets rather than a chosen metric and an explicit common fiber value. PublicationBridge gives both conversions.
3. The pseudo-arc exclusion does not assume a special presentation of Y. Its section is an embedding of the entire nondegenerate interval. The image of each closed half of that interval is a compact connected set; the halves meet, but neither includes the other. The pseudo-arc has nested intersecting subcontinua (Bing's hereditary indecomposability). The upstream library proves this as PseudoArcConstruction.hasNestedSubcontinua: https://topologybyexample.com/lean/Spaces/PseudoArc.html. An integration draft is in upstream/LewisAdapter.lean. Upstream currently pins Lean 4.37.0-rc1, whereas the core uses 4.34.1. A direct upstream build is not yet verified.

## Related work and novelty

W. Lewis, *Characterizations of the Pseudo-Arc*, Topology Proceedings 48 (2016), 49–63, Possible Characterization 7, p. 59, restates the weaker small-surjection question and notes the stronger precomposition property of the pseudo-arc. This is a third formulation addressed by the candidate, not an independent mathematical theorem. The indexed full text, including p. 59, was checked; direct PDF screenshot retrieval failed.

- R. Irwin and S. Solecki, *Projective Fraïssé limits and the pseudo-arc*, Transactions of the American Mathematical Society 358 (2006), 3077–3096, DOI 10.1090/S0002-9947-06-03928-6. Their approximation theorem for maps from the pseudo-arc is a natural methodological antecedent. The candidate uses only split continuous interval maps and retains an embedded interval; their pseudo-arc theorem does not by itself give this counterexample.
- A. Bartoš and W. Kubiś, *Hereditarily indecomposable continua as generic mathematical structures*, Selecta Math. 32, article 14 (2026), published 8 January 2026, https://doi.org/10.1007/s00029-025-01119-5. This is relevant to inverse Fraïssé sequences in topological categories. The countable split-map submonoid and exact factorization argument should be compared carefully with this framework.
- J. A. Toledo, *Small compact actions on chainable continua*, Canadian Journal of Mathematics 38 (1986), 563–575, DOI 10.4153/CJM-1986-028-8. An earlier construction already provides an indecomposable chainable continuum containing arcs and supporting small periodic homeomorphisms. That fact is not the same as the universal precomposition property studied here.
- The upstream catalogue still exposes the Lewis statement as an open problem declaration; that is not proof of global novelty or of its unresolved status in all literature.

Searches covered the likeness relation, epsilon-premaps, pseudo-arc characterizations, split/right-invertible interval maps, and projective Fraïssé limits. No source was found in this bounded search that explicitly establishes the candidate's exact conclusion for a non-pseudo-arc continuum. This is not a comprehensive priority search. Do not claim first proof, resolution of the stationary Knaster question, or independent referee acceptance.

See REVIEW_R52.md for the adversarial audit and explicit falsification questions. The upstream source revision and separate integration workflow are recorded in upstream/UPSTREAM.md.

## Acceptance criteria

- Core builds at the pinned Lean/Mathlib version and both existence theorems have only standard kernel axioms.
- The metric-to-topological-target bridge and strict uniform diameter bound compile.
- The actual upstream declaration is negated using its pseudo-arc model, with the appropriate pinned toolchain and a clean axiom report.
- The classical manuscript and code agree, including the distinction between choosing the normalization H first and refining the coordinate afterwards.
- Independent reviewer checks the scalar normalization, exact transport, original statements, and priority. A machine-checked proof is not a peer review.
- Authorship and AI disclosure must be confirmed by the human author before submission. No author contribution or independent review is asserted by this note.
