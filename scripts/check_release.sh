#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp /tmp/cichon-release-XXXXXX.lean)
log=$(mktemp)
trap 'rm -f "$tmp" "$log"' EXIT
cat > "$tmp" <<'LEAN'
import Cichon
example : CichonR45.Counterexample := CichonR45.counterexample
example := CichonR45.cichon_counterexample
#print axioms CichonR45.counterexample
#print axioms CichonR45.cichon_counterexample
#print axioms CichonR45.topologicalPremap_of_metric
#print axioms CichonR45.likeness_uniform_diameter
#print axioms CichonR45.lewis_characterization_false
#print axioms CichonR45.uniformLikeness_of_premap
#print axioms CichonR45.cichon_characterization_false
LEAN
lake env lean "$tmp" | tee "$log"
python3 - "$log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
if 'sorry' in s.lower() or 'warning:' in s.lower():
    raise SystemExit('Non-clean release elaboration')
allowed={'propext','Classical.choice','Quot.sound'}
for name in ["CichonR45.counterexample","CichonR45.cichon_counterexample","CichonR45.topologicalPremap_of_metric","CichonR45.likeness_uniform_diameter","CichonR45.lewis_characterization_false","CichonR45.uniformLikeness_of_premap","CichonR45.cichon_characterization_false"]:
    lines=[line for line in s.splitlines() if name in line]
    if len(lines)!=1:
        raise SystemExit('Missing or ambiguous axiom report for '+name)
    line=lines[0]
    m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",line)
    if not m:
        if 'does not depend on any axioms' in line: continue
        raise SystemExit('No kernel axiom report found for '+name)
    found={x.strip() for x in m.group(1).split(',') if x.strip()}
    if found-allowed: raise SystemExit('Unexpected kernel dependencies: '+str(found-allowed))
    print(name, 'kernel dependency allowlist passed:', sorted(found))
PY
