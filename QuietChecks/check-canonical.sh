#!/usr/bin/env bash
# Use a single copy of the common subdivision definitions in both imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/canonical.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to the compiled dependencies}"
cd "$out"
lean --version
compile() {
  lean -j1 -o "$1.olean" "$1.lean" 2>&1 | tee "$1.log"
  if grep -Eq 'sorryAx|error:|warning:' "$1.log"; then exit 1; fi
}
if [[ ${PRIME_COMBINED:-0} == 1 ]]; then
  python3 "$here/assemble_mirror.py" "${MIRROR_SRC:?Absolute path to the reflection VOAProof directory}" MirrorCore.lean | tee inputs
  compile MirrorCore
fi
for m in CopyTrace ReportCurrent CanonicalGoal; do
  if [[ ${PRIME_COMBINED:-0} == 1 ]]; then
    sed -e 's/^import PrimeCopies$/import PrimeCheck/' \
        -e 's/^import PrimeGenerators$/import PrimeCheck/' \
        -e 's/^import PrimeCanonical$/import PrimeCheck/' \
        -e 's/^import MirrorResult$/import MirrorCore/' \
        -e '/^import MirrorSupports$/d' "$here/$m.lean" > "$m.lean"
  else
    cp "$here/$m.lean" .
  fi
  compile "$m"
done
cat CopyTrace.log ReportCurrent.log CanonicalGoal.log > canonical-verification.txt
python3 - <<'PY'
from pathlib import Path
import re
reports = Path("canonical-verification.txt").read_text().splitlines()
names = {"Copy.asSum", "target_realized", "report_current", "through_generators",
         "report_grid", "report_unique", "canonical_goal", "local_goal"}
seen = set()
for line in reports:
    m = re.fullmatch(r"'MonsterRoute\.Canonical\.Subdivision\.(.+)' depends on axioms: \[(.*)\]", line)
    if not m or set(m[2].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected report {line}")
    seen.add(m[1])
if seen != names or len(reports) != len(names):
    raise SystemExit(f"Unexpected report inventory {seen}")
PY
echo "Reports in $out/canonical-verification.txt"

check_more() {
  local report=$1
  shift
  : > "$report-verification.txt"
  for m in "$@"; do
    if [[ ${PRIME_COMBINED:-0} == 1 ]]; then
      sed 's/^import PrimeCoherence$/import SignCheck/' "$here/$m.lean" > "$m.lean"
    else
      cp "$here/$m.lean" .
    fi
    compile "$m"
    cat "$m.log" >> "$report-verification.txt"
  done
  diff -u "$here/$report-verification.txt" "$report-verification.txt"
  echo "Reports in $out/$report-verification.txt"
}
check_more rows GoalFromRows GoalFromSource
if [[ ${WITH_SIGNS:-0} == 1 ]]; then
  check_more sign GoalFromSigns
  check_more actions GoalFromActions
  check_more ordinary GoalFromOrdinary
fi
