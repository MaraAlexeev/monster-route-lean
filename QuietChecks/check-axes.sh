#!/usr/bin/env bash
# Require the mirror build through InversionUnique and the group imports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/sharp.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the mirror and group builds}"
cd "$out"
cp "$here/../VOAProof/Bridge/WithGeneration.lean" .
if [[ ${GROUP_COMBINED:-0} == 1 ]]; then
  sed 's/^import ActualLift$/import ExactGroupCheck/' "$here/SharpFromAxes.lean" > SharpFromAxes.lean
else
  cp "$here/SharpFromAxes.lean" .
fi
lean --version
for m in WithGeneration SharpFromAxes; do
  lean -j1 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
  if grep -Eq 'sorryAx|warning:|error:' "$m.log"; then exit 1; fi
done
python3 "$here/series_audit.py" SharpFromAxes.log
diff -u "$here/axes-verification.txt" SharpFromAxes.log
