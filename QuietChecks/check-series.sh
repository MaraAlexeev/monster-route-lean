#!/usr/bin/env bash
# Reuse the canonical check's output directory on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/series.XXXXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:${LEAN_PATH:?Include the canonical check with signs}"
cd "$out"
lean --version
check() {
  lean -j1 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { cat "$1.log"; exit 1; }
  python3 "$here/series_audit.py" "$1.log"
  diff -u "$here/$2-verification.txt" "$1.log"
}
python3 "$here/assemble_series.py" "${MIRROR_SRC:?Absolute reflection VOAProof path}" \
  "${SUBDIVISION_SRC:?Absolute subdivision VOAProof path}" . > series-sources
diff -u "$here/series-sources.txt" series-sources
check SeriesCore series-core
sed -e 's/^import MirrorCoherent$/import SeriesCore/' -e '/^import MirrorSubgroup$/d' \
  "$here/GoalFromSeries.lean" > GoalFromSeries.lean
check GoalFromSeries series
