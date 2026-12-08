#!/usr/bin/env bash
# Requires compiled local modules, the mirror and grid, and LeanVOA.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/quiet-edge.XXXXXXXX")
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to the compiled dependencies}"
lean --version | tee "$out/log"
check() {
  local m=$1
  if [[ ( $m == QuietMirror || $m == CopyTrace ) && ${MIRROR_COMBINED:-0} == 1 ]]; then
    sed -e 's/^import MirrorExtension$/import Mirror/' -e 's/^import PrimeCopies$/import Mirror/' \
      "$here/$m.lean" > "$out/$m.lean"
  else
    cp "$here/$m.lean" "$out/$m.lean"
  fi
  (cd "$out" && lean -j1 -o "$m.olean" "$m.lean") 2>&1 | tee -a "$out/log"
}
check CopyTrace
check QuietMirror
check QuietEdge
check EdgeFromFusion
if grep -Eq 'sorryAx|error:|warning:' "$out/log"; then exit 1; fi
grep -q 'Subdivision.quiet_edge_of_traces.*depends on axioms' "$out/log"
grep -q 'Subdivision.quiet_edge.*depends on axioms' "$out/log"
grep -q 'Subdivision.edge_from_fusion.*depends on axioms' "$out/log"
echo "Verification output in $out"
