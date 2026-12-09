#!/usr/bin/env bash
# Reuse the directory printed by check-series.sh on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/ordinary.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the completed series check and dependencies}"
cd "$out"
lean --version
compile() {
  echo "Checking $1"
  lean -DmaxSynthPendingDepth=3 -j1 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$1.log"; then cat "$1.log"; exit 1; fi
}
python3 "$here/assemble_ordinary.py" "${LEAN_VOA_ROOT:?Set the LeanVOA root}" "$here/ordinary-sources.txt" .
for m in PentagonInputs FivePointInputs PentagonFinal HexagonFinal SimpleObjects; do
  compile "$m"
done
python3 "$here/assemble_law.py" "${SUBDIVISION_SRC:?Set the subdivision VOAProof path}" OrdinaryLaw.lean > law-sources
diff -u "$here/law-sources.txt" law-sources
compile OrdinaryLaw
sed -e 's/^import HuangCorrespondence$/import OrdinaryLaw/' \
    -e '/^import VOA.Huang.HexagonCloseResidual$/d' "$here/UseOrdinary.lean" > UseOrdinary.lean
compile UseOrdinary
python3 "$here/series_audit.py" OrdinaryLaw.log UseOrdinary.log
diff -u "$here/law-verification.txt" OrdinaryLaw.log
diff -u "$here/use-ordinary-verification.txt" UseOrdinary.log
