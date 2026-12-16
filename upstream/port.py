"""Apply the one known API compatibility patch to the staged upstream copy.
Do not modify the certified core source tree. Fail on any unexpected input."""
from pathlib import Path
import sys

p = Path(sys.argv[1]) / "Cichon" / "Split.lean"
old = "    TopologicalSpace.Subtype.secondCountableTopology _"
new = """    TopologicalSpace.Subtype.secondCountableTopology
      ({f : C(I,I) | ∃ s : C(I,I), ∀ t, f (s t) = t} : Set (C(I,I)))"""
s = p.read_text(encoding="utf-8")
if s.count(old) != 1:
    raise SystemExit("Expected exactly one old subtype-instance invocation")
p.write_text(s.replace(old, new), encoding="utf-8")
print("Applied explicit subtype set argument (upstream copy only).")
