#!/usr/bin/env bash
# Run under the same lake env as compile-stage.sh, after the baseline.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "${1:?Pass the checked stage directory}" && pwd)
export LEAN_PATH="$src:${LEAN_PATH:?Run under lake env}"
lean -j1 -DmaxSynthPendingDepth=3 -DsynthInstance.maxHeartbeats=250000 \
  -DmaxHeartbeats=4000000 -R "$here" -o "$src/Passage.olean" "$here/Passage.lean" \
  > "$src/Passage.log" 2>&1 || { cat "$src/Passage.log"; exit 1; }
diff -u "$here/passage-verification.txt" "$src/Passage.log"
cat "$src/Passage.log"
