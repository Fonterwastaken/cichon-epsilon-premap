# Cichon epsilon-premap
Candidate counterexample to Cichon Problem 16 and Lewis Question 13. Research in progress; not a certified solution.

The proposed classical proof is in Proof_R45.md. AUDIT_R45.md records the earlier draft. This repository starts the actual CI-backed formalization. Lean core lemmas are not an unconditional existence proof. The separate release gate MUST fail until the complete theorem is proved.

Run: lake build; python3 tests/verify_pl.py; bash scripts/check_release.sh.
