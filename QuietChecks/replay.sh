#!/usr/bin/env bash
# Run in a new output directory. The three source trees are read only.
# Lake writes build products in its own LeanVOA checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# -ne 4 ]]; then
  echo "Usage: bash replay.sh LEAN_VOA_ROOT SUBDIVISION_ROOT REFLECTION_ROOT NEW_OUTPUT" >&2
  exit 2
fi
v=$(cd "$1" && pwd)
python3 "$here/prepare_route.py" "$v" "$2" "$3" "$4"
out=$(cd "$4" && pwd)
cd "$v/MoonshineCFSG"
lean --version | grep -F '4.35.0-rc3'
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
targets=()
while read -r m; do
  case "$m" in Lean|Std) continue;; esac
  targets+=("+$m:olean")
done < "$here/external-imports.txt"
lake build "${targets[@]}"
lake env bash "$here/compile-stage.sh" "$out"
