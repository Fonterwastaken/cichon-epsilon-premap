# R58 — independent review packet

Start with [the proof](MANUSCRIPT_R56.md), then reproduce the exact revision below. This packet is not an independent review or a claim of priority.

## What the proof says

There exists a nondegenerate compact connected metric space `Y` containing an embedded arc such that, for every continuous surjection `q:Y→X` onto a nondegenerate metrizable continuum and every `ε > 0`, there is a homeomorphism `h:Y→Y` with `sup_z diam((q∘h)⁻¹(z)) < ε`. The pseudo-arc contains no such arc.

- **Lewis, Question 13 (2007):** the upstream Lean declaration is negated directly using its own pseudo-arc. This is stronger than merely producing some other small-fibre map onto each image.
- **Cichoń–Krupski–Omiljanowski, Problem 16 (2008), p. 2036:** take the surjection `q∘h` as the witness to likeness. Problem 16 says “each continuous image”; Fact 15 immediately before it explicitly restricts to nondegenerate images. This qualification is essential: a singleton target has a fibre of diameter `diam(Y)`. See [the original paper](https://doi.org/10.1016/j.topol.2007.04.018).
- [Lewis's 2016 survey, p. 59](https://topology.nipissingu.ca/tp/reprints/v48/tp48004.pdf#page=12) restates the weaker question as Possible Characterization 7 and explicitly excludes singleton targets. Do not confuse this with its Characterization 15, which asks for uniform approximation between two maps.
- No claim is made that this particular continuum is the Knaster bucket-handle mentioned in the footnote.

### A scope check: no common homeomorphism for even two fixed maps

This observation is classical and is not part of the Lean certificate. In any nondegenerate metric continuum let `p:Y→[0,1]` be continuous and onto (normalize the distance from a fixed point). Set `q₁=max(0,2p−1)` and `q₂=min(1,2p)`, both onto. For every homeomorphism `h`, the fibre over 0 of `q₁∘h` and the fibre over 1 of `q₂∘h` cover `Y` and intersect at a point with `p(h(x))=1/2`. The triangle inequality gives `diam(Y) ≤ diam(A)+diam(B)` for these fibres. Thus one of them has diameter at least `diam(Y)/2`. In particular the order `∀q ∀ε ∃h` cannot be replaced by a single `h` working even for this pair at all small tolerances.

## Reproduce from a clean checkout

These steps were transcribed from two successful jobs at the same proof commit. They have not yet been rerun by an outside reviewer. Requires Git, Python 3, Bash, Lean's elan toolchain manager, and access to Mathlib's cache.

```bash
git clone https://github.com/Fonterwastaken/cichon-epsilon-premap.git
cd cichon-epsilon-premap
git checkout --detach 2b0ff86dc817281910c17292c86d53e534c1959e
set -euo pipefail
lake update
lake exe cache get
lake build
python3 tests/verify_pl.py
bash scripts/check_release.sh
```

[Core CI job (Lean and Mathlib 4.34.1)](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/50184074163/job/154764170721): require all seven allowlist reports, not merely a successful numerical test.

From the same clean proof checkout, in a separate upstream tree:

```bash
git clone https://github.com/DRMacIver/topology-by-example.git upstream-checkout
git -C upstream-checkout checkout --detach 876cd3a371541e68bfd49dc624e1744d39abf647
cp -r Cichon upstream-checkout/lean/
cp Cichon.lean upstream-checkout/lean/
cp upstream/LewisAdapter.lean upstream-checkout/lean/
python3 upstream/port.py upstream-checkout/lean
printf '\n[[lean_lib]]\nname = "Cichon"\n' >> upstream-checkout/lean/lakefile.toml
(
  set -euo pipefail
  cd upstream-checkout/lean
  lake exe cache get
  lake build Cichon +TopologyByExample.OpenProblems.Opit2Ch18To37
  lake env lean LewisAdapter.lean | tee upstream-proof.log
  python3 ../../upstream/check_axioms.py upstream-proof.log
)
```

[Exact-statement CI job (Lean 4.37.0-rc1)](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/50184074282/job/154764170866): require both `lewis_epsilon_premap_counterexample` and `cichon_exact_diameter_counterexample`, with no dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. The port edits only the staged copy. The second negation is the repository's strict-diameter rendering of the printed likeness question; the first is definitionally the upstream declaration. No Lean result is claimed for the two-map scope check above.

## What to try to break

1. **Quantifiers and the original source.** Check the nondegenerate-image reading and the precise order: choose a surjection and tolerance first, then a homeomorphism. The tolerance margin is halved before taking a supremum.
2. **Scalar normalization with no monotone branch.** Check the ramp induction in §4 and that §5 fixes the normalizer before refining coordinates. Bounded Tietze repairs the approximate section to an exact one; only then does density apply.
3. **Transport and priority.** Check the alternating factorizations in §3 for exact cofinal compatibility. Compare the category of split maps, not all interval surjections, with [Bartoš–Kubiś](https://doi.org/10.1007/s00029-025-01119-5). [Toledo](https://doi.org/10.4153/CJM-1986-028-8) gives earlier arc-containing examples with small periodic homeomorphisms, not on its face this universal precomposition statement. Verify whether an earlier source proves the same statement.

Please separate (i) build results at the pinned revisions, (ii) mathematical objections, and (iii) bibliographic priority. Extensive AI assistance was used; authorship and disclosure should be confirmed by the author before submission. No reviews or endorsements are implied.
