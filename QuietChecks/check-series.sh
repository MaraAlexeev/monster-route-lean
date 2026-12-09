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
python3 "$here/assemble_tensor.py" "${LEAN_VOA_ROOT:?Absolute LeanVOA v1.1 path}" SeriesTensor.lean > tensor-sources
diff -u "$here/tensor-sources.txt" tensor-sources
lean -j1 -o SeriesTensor.olean SeriesTensor.lean > SeriesTensor.log 2>&1 || { cat SeriesTensor.log; exit 1; }
if grep -Eq 'sorryAx|uses .sorry.|error:' SeriesTensor.log; then cat SeriesTensor.log; exit 1; fi
sed -e 's/^import VOA.Huang.BraidRibbonBraiding$/import SeriesTensor/' \
  -e '/^import VOA.Huang.TensorCatEvaluation$/d' SeriesNative.lean > SeriesNativeBatch.lean
check SeriesNativeBatch native-core
sed 's/^import MirrorFromHuang$/import SeriesNativeBatch/' "$here/GoalFromNative.lean" > GoalFromNative.lean
check GoalFromNative native
