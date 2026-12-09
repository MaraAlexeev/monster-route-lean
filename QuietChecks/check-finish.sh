#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/monster.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the direct and logarithmic outputs and all dependencies}"
cd "$out"
lean --version
sed -e 's/^import RegularUnit$/import Direct19/' \
    -e 's/^import CyclicDescent$/import Direct05/' \
    -e 's/^import VOA.Classification.COne.McRaeO5bMain$/import LogBatch20/' \
    -e '/^import VOA.Classification.COne.McRaeO7Main$/d' \
    -e 's/^import VOA.Classification.COne.McRaeM2TensorEvaluation$/import LogBatch05/' \
    -e '/^import VOA.Huang.SchurWeylDLMProofFinGen$/d' "$here/UseLogarithmic.lean" > Direct20.lean
sed -e 's/^import UseLogarithmic$/import Direct20/' -e 's/^import UseOrdinary$/import Direct18/' \
    -e 's/^import VOA.Huang.GenusOneG1fSeparation$/import GenusBatch10/' "$here/AllTurns.lean" > Direct21.lean
sed -e 's/^import AllTurns$/import Direct21/' -e 's/^import SharpFromAxes$/import CurrentSharp/' "$here/MonsterGoal.lean" > MonsterGoal.lean
for m in Direct20 Direct21 MonsterGoal; do
  echo "Checking $m"
  lean -DsynthInstance.maxHeartbeats=250000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 -j1 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  if grep -Eq 'sorryAx|warning:|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done
python3 "$here/series_audit.py" Direct20.log Direct21.log
diff -u "$here/logarithmic-verification.txt" Direct20.log
diff -u "$here/all-turns-verification.txt" Direct21.log
python3 "$here/axiom_reports.py" MonsterGoal.log
diff -u "$here/monster-verification.txt" MonsterGoal.log
