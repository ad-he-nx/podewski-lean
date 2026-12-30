#!/usr/bin/env bash
# Run from a checkout with the pinned mathlib cache available.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build
mkdir -p .lake/audit
lake env lean -DwarningAsError=true Verify.lean | tee .lake/audit/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
names = {"MF.Expansion.eventually_rotation", "MF.Expansion.no_cofinal_expansion", "MF.simultaneous", "MF.difference_interval",
         "MF.no_cofinal_family", "MF.isAlgClosed_of_commute", "MF.algebraicallyClosed",
         "UP0540", "UP0540_finite_parameters"}
found = set()
for line in Path(".lake/audit/axioms.log").read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if not match:
        continue
    axioms = set(match[2].split(", "))
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom list for {match[1]}: {axioms}")
    found.add(match[1])
if found != names:
    raise SystemExit(f"Audit targets differ: {names ^ found}")
print("All nine axiom checks passed.")
PY
if [[ "${1:-}" == "--replay" ]]; then
    lake env leanexport MinimalFields -- UP0540 MF.algebraicallyClosed UP0540_finite_parameters MF.Expansion.no_cofinal_expansion MF.simultaneous > .lake/audit/UP0540.ndjson
    lake env leanchecker --from-export .lake/audit/UP0540.ndjson
    lake env leanchecker-paranoid --from-export .lake/audit/UP0540.ndjson
fi
