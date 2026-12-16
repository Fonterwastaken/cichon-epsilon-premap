# R53: verified core certificate

**Core verification succeeded.** This is a completed GitHub Actions run, not a queued check or an assertion based on code inspection.

- Proof revision: [5dc5746284f6e0abe646635104f0415d24b917cd](https://github.com/Fonterwastaken/cichon-epsilon-premap/commit/5dc5746284f6e0abe646635104f0415d24b917cd)
- Workflow: [Lean proof verification, run 22](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/49749664164)
- Job: [core](https://github.com/Fonterwastaken/cichon-epsilon-premap/actions/runs/49749664164/job/153257659707)
- Lean and Mathlib v4.34.1; build, regression tests, and final axiom gate all returned success.
- Both unconditional existence statements and five bridges were checked. Each uses only Classical.choice, Quot.sound, and propext; no sorryAx or custom axiom.

## Verbatim selected verification output

```text
2026-12-16T08:11:08.6843956Z Build completed successfully (8944 jobs).
2026-12-16T08:11:09.2796377Z 16 deterministic pairs passed (including decreasing and multi-knot branches).
2026-12-16T08:11:09.2796741Z 250 randomized pairs passed, all equalities on all rational PL breakpoints.
2026-12-16T08:11:09.2797011Z 6 finite extension demands passed exactly.
2026-12-16T08:11:09.2797229Z 100 finite ordered-ramp normalizations passed the exact 1/12 error bound.
2026-12-16T08:11:13.3016094Z CichonR45.counterexample kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3016752Z CichonR45.cichon_counterexample kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3017390Z CichonR45.topologicalPremap_of_metric kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3018096Z CichonR45.likeness_uniform_diameter kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3018792Z CichonR45.lewis_characterization_false kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3019487Z CichonR45.uniformLikeness_of_premap kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
2026-12-16T08:11:13.3020176Z CichonR45.cichon_characterization_false kernel dependency allowlist passed: ['Classical.choice', 'Quot.sound', 'propext']
```

The formal conclusion is the existence of a compact, connected, nontrivial metric space with a continuous injection of the unit interval and the universal epsilon-premap property. The strict-diameter and topological-target bridges were also checked, as were negations of the Cichon and Lewis characterizations for any comparison space satisfying hereditary nesting. The pseudo-arc has that nesting property. The separate adapter to the exact upstream declaration (Lean v4.37.0-rc1) failed initially at Split.lean:40, a subtype type-inference incompatibility, and a port-only patch is being tested. This does not invalidate the successful 4.34.1 certificate.

The certificate is evidence of mathematical correctness of the stated Lean propositions, not of journal acceptance, priority, or independent refereeing. The additional classical indecomposability check is not separately machine-checked.
