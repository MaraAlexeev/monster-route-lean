#!/usr/bin/env bash
# Reuse the directory printed by check-genus.sh on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/logarithmic.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the completed genus check and dependencies}"
cd "$out"
lean --version
compile() {
  echo "Checking $1"
  lean -DmaxSynthPendingDepth=3 -j1 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$1.log"; then cat "$1.log"; exit 1; fi
}
python3 "$here/assemble_log.py" "${LEAN_VOA_ROOT:?Set the LeanVOA root}" "$here/ordinary-sources.txt" "$here/genus-sources.txt" "$here/log-sources.txt" .
for file in LogBatch*.lean; do compile "${file%.lean}"; done
sed -e 's/^import VOA.Classification.COne.McRaeO5bMain$/import LogBatch20/' \
    -e '/^import VOA.Classification.COne.McRaeO7Main$/d' \
    -e 's/^import VOA.Classification.COne.McRaeM2TensorEvaluation$/import LogBatch05/' \
    -e '/^import VOA.Huang.SchurWeylDLMProofFinGen$/d' "$here/UseLogarithmic.lean" > UseLogarithmic.lean
sed 's/^import VOA.Huang.GenusOneG1fSeparation$/import GenusBatch10/' "$here/AllTurns.lean" > AllTurns.lean
compile UseLogarithmic
compile AllTurns
python3 "$here/series_audit.py" UseLogarithmic.log AllTurns.log
diff -u "$here/logarithmic-verification.txt" UseLogarithmic.log
diff -u "$here/all-turns-verification.txt" AllTurns.log
