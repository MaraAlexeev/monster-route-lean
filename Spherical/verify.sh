#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Supply the path to Sphere-Packing-Lean}"
rev=1e98fb493088948ca7bbf47d7faed49cc5b39fc4
[[ $(git rev-parse HEAD) == "$rev" ]] || { echo "Expected Sphere-Packing-Lean $rev" >&2; exit 1; }
lake build SpherePacking.Dim24.Uniqueness.BS81.KissingUniqueness
out=$(mktemp -d "${TMPDIR:-/tmp}/kissing-check.XXXXXXXX")
{
  echo "Sphere-Packing-Lean $rev"
  lake env lean --version
  lake env lean "$here/Uniqueness.lean"
} | tee "$out/report.txt"
python3 - "$out/report.txt" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
reports = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s, re.M)
expected = {"unit_kissing_unique", "orthogonal_match", "kissing_configuration_unique_24_bs81"}
if {name.split(".")[-1] for name, _ in reports} != expected:
    raise SystemExit("Missing axiom report")
for name, deps in reports:
    if set(map(str.strip, deps.split(","))) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies in {name}: {deps}")
PY
echo "Checked spherical uniqueness. Report in $out/report.txt"
