#!/usr/bin/env bash
# The final check uses the current sharp result and one set of Moonshine imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/direct.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the current sharp and genus checks and all dependencies}"
cd "$out"
lean --version
mkdir named
python3 "$here/assemble_named.py" "$here/route-sources.txt" named "$here/../VOAProof" "$here" "${SUBDIVISION_SRC:?Set the subdivision VOAProof path}" "$@"
python3 "$here/select_prime.py" named "$here/../VOAProof" .
cp named/Named03.lean .
sed -e 's/^import UseOrdinary$/import Direct18/' -e 's/^import SharpFromAxes$/import CurrentSharp/' \
    -e 's/^import VOA.Huang.GenusOneG1fSeparation$/import GenusBatch10/' "$here/RegularMonster.lean" > RegularMonster.lean
for m in Named03 Direct04 Direct05 Direct{11..19} RegularMonster; do
  echo "Checking $m"
  lean -DsynthInstance.maxHeartbeats=250000 -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 -j1 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done
python3 "$here/axiom_reports.py" Named03.log Direct*.log RegularMonster.log > direct-verification.txt
diff -u "$here/direct-verification.txt" direct-verification.txt
diff -u "$here/regular-monster-verification.txt" RegularMonster.log
