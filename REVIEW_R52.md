# R52 adversarial review record

This is an author-side AI-assisted audit, not a referee report or an independent endorsement.

## Proof obligations

| Obligation | Review finding | Evidence still required |
|---|---|---|
| Split map amalgamation | Four path quarters give exact equality, and sections for both maps; no path connectedness of the entire pullback is assumed. | Already separately kernel-checked (run 17). |
| Countability | Closure adds only countably many products and chosen witness pairs; density comes from the seed, not from all surjections. | Already separately kernel-checked. |
| Universal factorization | Enumerated pairs (i,k) are scheduled only at n>=i. Stage identity and composition allow arbitrary later levels. | Already separately kernel-checked. |
| Inverse limit geometry | Fix a single family of sections. Their images are nested arcs; every point is a limit of section-projection images. Compactness, connectedness and nondegeneracy do not require local connectedness. | Separate compactness/connectedness results checked; final assembly pending. |
| Exact transport | Alternating diagrams use two strictly increasing cofinal index sequences. The two induced maps are inverses on all cofinal coordinates and hence globally. | Already separately kernel-checked. |
| Normalization | For a nonconstant interval function, use last minimum before a larger value (or negate the function). Tail minima are strictly above the initial value by compactness, irrespective of how small the gaps become. Each new pair of ramps has discrepancy at most one; previous pairs are saturated on that part. Scaling and a small strict ramp give arbitrarily small error and an embedded comparison arc. | normalize_arc separately kernel-checked. |
| Scalar approximation | Select nonconstant restriction to a section by uniform approximation. Fix H before increasing m. The projected embedded arc remains injective because the bonding map recovers the earlier parameter. Bounded Tietze repairs the map there and density approximates the repaired split map. | split_repair checked separately; scalar_approximation pending. |
| Quantifiers | Construction is independent of q, X, epsilon. q need not be monotone, open, finite-to-one, or have a special quotient description. Distance to a target point gives a nonconstant scalar by surjectivity. | Complete counterexample theorem and all axiom dependencies pending. |
| Strict diameters | Apply pairwise bound with epsilon/2; diameter <= epsilon/2 < epsilon. No claim that a pointwise strict bound at epsilon alone implies a strict supremum bound. | PublicationBridge pending. |
| Pseudo-arc exclusion | Embedded interval's two closed halves are nonnested intersecting compact connected subsets. The actual upstream pseudo-arc model has the nested-subcontinua theorem. | Exact pinned adapter pending. |

## Falsification prompts for an external referee

1. Can an arbitrary continuous nonconstant function on I fail the normalized subarc lemma? Check the last-minimum and ramp induction, not just polygonal examples.
2. Is the section coherence identity used consistently when the normalization is chosen at level l and approximation at m>=l?
3. Is the topology on the inverse limit the same as the metric topology used for uniform estimates? Check Mathlib's countable product construction and subtype metric, and the final assembly.
4. Is the repaired map genuinely split, with the exact continuous right inverse j, rather than approximately split?
5. Does the exact transport proof preserve the direction of all arrows and the order of composition?
6. Do the conclusions match both the nondegenerate-image likeness question and the stronger fixed-q precomposition question? The extra question about the stationary Knaster bucket-handle is explicitly not claimed.
7. Is the construction already present in continuum theory under a different name, or does an earlier theorem imply the same result? Compare Lewis 1984, 2007, 2016, Irwin–Solecki 2006, Bartoš–Kubiś 2026, and the literature on projective limits of retractions.

## Bibliographical corrections and scope

Cichoń–Krupski–Omiljanowski (2008), pp. 2031–2040, DOI 10.1016/j.topol.2007.04.018, Problem 16, p. 2036: the text omits “nondegenerate” for images in the question but the preceding Fact 15 and the question's intended meaning require it. Literally including singleton images would make the premise impossible for nondegenerate spaces.

Lewis (2016), *Characterizations of the Pseudo-Arc*, Possible Characterization 7, p. 59, explicitly excludes degenerate images; it also notes the stronger precomposition property of the pseudo-arc. Characterization 15 involves approximation of an arbitrary prescribed map to a chainable continuum, not just small fibers. Our argument does not assert Characterization 15 for the constructed space. Source: https://topology.nipissingu.ca/tp/reprints/v48/tp48004.pdf (indexed full text was available; direct PDF screenshot retrieval failed).

Bartoš–Kubiś, *Hereditarily indecomposable continua as generic mathematical structures*, Selecta Math. 32, article 14 (2026), published 8 January 2026, DOI 10.1007/s00029-025-01119-5. The general framework mentions retractions; its main genericity results concern full categories of surjections or dominating subcategories. The split-map subcategory here is not asserted to be dominating in that ambient category. An arbitrarily crooked surjection cannot be uniformly close to a split map at sufficiently small tolerance, since every split map has an entire monotone branch. The candidate does not follow directly from the cited genericity theorem. Priority remains open.

Irwin–Solecki (2006), DOI 10.1090/S0002-9947-06-03928-6, is verified against the University of Illinois bibliographic record; projective homogeneity is distinct from the conclusion here.

## Release decision

Not ready to assert a certified solution: at the time of this record the latest core runs 18–21 were queued, so neither the final theorem nor the pinned upstream check had passed. A green build alone is insufficient without matching theorem statements and kernel dependency audit. No external referee has reviewed this work in this iteration. No submission or claim of priority has been made.
