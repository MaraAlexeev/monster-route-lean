#!/usr/bin/env bash
# Recheck the sharp result on the current route sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/current.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include compiled route, ExactGroupCheck and their dependencies}"
cd "$out"
lean --version
python3 "$here/assemble_named.py" "$here/sharp-sources.txt" . "$here/../VOAProof"
{
  sed -n '1,2s/^import InversionUnique$/import Named02/;1,2p' "$here/../VOAProof/Bridge/WithGeneration.lean"
  echo 'import ExactGroupCheck'
  tail -n +3 "$here/../VOAProof/Bridge/WithGeneration.lean"
  tail -n +3 "$here/SharpFromAxes.lean"
} > CurrentSharp.lean
for m in Named01 Named02 CurrentSharp; do
  echo "Checking $m"
  lean -DmaxSynthPendingDepth=3 -j1 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  if grep -q 'warning:' "$m.log"; then cat "$m.log"; exit 1; fi
done
python3 "$here/axiom_reports.py" Named01.log Named02.log CurrentSharp.log > current-verification.txt
diff -u "$here/current-verification.txt" current-verification.txt
