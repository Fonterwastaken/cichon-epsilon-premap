#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp /tmp/cichon-release-XXXXXX.lean)
log=$(mktemp)
trap 'rm -f "$tmp" "$log"' EXIT
cat > "$tmp" <<'LEAN'
import Cichon
example : CichonR45.Counterexample := CichonR45.counterexample
#print axioms CichonR45.counterexample
LEAN
lake env lean "$tmp" | tee "$log"
python3 - "$log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
if 'sorry' in s.lower() or 'warning:' in s.lower():
    raise SystemExit('Non-clean release elaboration')
m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",s,re.S)
if not m:
    if 'does not depend on any axioms' in s: sys.exit(0)
    raise SystemExit('No kernel axiom report found')
allowed={'propext','Classical.choice','Quot.sound'}
found={x.strip() for x in m.group(1).split(',') if x.strip()}
if found-allowed: raise SystemExit('Unexpected kernel dependencies: '+str(found-allowed))
print('Kernel dependency allowlist passed:',sorted(found))
PY
