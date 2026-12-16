"""Fail closed unless both exact upstream claims have standard kernel axioms."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NAMES = ("lewis_epsilon_premap_counterexample", "cichon_exact_diameter_counterexample")
s = Path(sys.argv[1]).read_text()
if "sorry" in s.lower() or "error:" in s.lower() or "warning:" in s.lower():
    raise SystemExit("Unclean upstream elaboration")
for name in NAMES:
    lines = [line for line in s.splitlines() if name in line]
    if len(lines) != 1:
        raise SystemExit(f"Missing/ambiguous axiom report: {name}")
    line = lines[0]
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
    if m:
        actual = {part.strip() for part in m.group(1).split(",") if part.strip()}
    elif "does not depend on any axioms" in line:
        actual = set()
    else:
        raise SystemExit(f"Invalid report: {name}")
    if actual - ALLOWED:
        raise SystemExit(f"Unexpected dependencies: {actual - ALLOWED}")
    print(f"{name}: verified allowlist {sorted(actual)}")
