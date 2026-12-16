# Pinned upstream integration
Repository: https://github.com/DRMacIver/topology-by-example
Commit: 876cd3a371541e68bfd49dc624e1744d39abf647
Lean: v4.37.0-rc1
Mathlib: d747d5237e0ed5c590edf2e8a9bf17702373c0a4

At this revision the exact Lewis statement is in TopologyByExample.OpenProblems.Opit2Ch18To37 and IsMetricContinuum is definitionally (Nontrivial ∧ CompactSpace ∧ ConnectedSpace ∧ T2Space) ∧ MetrizableSpace. PseudoArcConstruction.hasNestedSubcontinua is the required exclusion theorem. The adapter checks both the literal Lewis declaration and the strict-diameter Cichon formulation against the actual upstream pseudo-arc. The upstream workflow checks both reports separately against the standard kernel allowlist. Compilation remains pending; toolchain compatibility is not asserted.
