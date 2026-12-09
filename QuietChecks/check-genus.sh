#!/usr/bin/env bash
# Reuse the directory printed by check-ordinary.sh on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/genus.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the completed ordinary check and dependencies}"
cd "$out"
lean --version
compile() {
  echo "Checking $1"
  lean -DmaxSynthPendingDepth=3 -j1 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$1.log"; then cat "$1.log"; exit 1; fi
}
python3 "$here/assemble_genus.py" "${LEAN_VOA_ROOT:?Set the LeanVOA root}" "$here/ordinary-sources.txt" "$here/genus-sources.txt" .
for file in GenusBatch*.lean; do compile "${file%.lean}"; done
sed 's/^import VOA.Huang.GenusOneG1fSeparation$/import GenusBatch10/' "$here/UseRows.lean" > UseRows.lean
compile UseRows
python3 "$here/series_audit.py" UseRows.log
diff -u "$here/use-rows-verification.txt" UseRows.log

compile UseEigen
grep "^'VOA.Huang.GenusOneG1f.fusionEigenInput_holds' depends on axioms:" GenusBatch10.log > genus-verification.txt
python3 "$here/series_audit.py" genus-verification.txt UseEigen.log
diff -u "$here/genus-verification.txt" genus-verification.txt
diff -u "$here/use-eigen-verification.txt" UseEigen.log
