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
# Some CFSG sources read certificate data relative to the working directory.
for tree in CFSG Certificates; do
  if [[ ! -e $tree && ! -L $tree ]]; then
    ln -s "../.lake/packages/cfsg/$tree" "$tree"
  fi
done
lean --version | grep -F '4.35.0-rc3'
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
targets=()
while read -r m; do
  case "$m" in Lean|Std) continue;; esac
  targets+=("+$m:olean")
done < "$here/external-imports.txt"
# SOURCE_ONLY=1 requires a new upstream checkout with no Lean objects.
# Git checkouts of the pinned packages can already be present.
if [[ ${SOURCE_ONLY:-0} == 1 ]]; then
  unset LEAN_PATH LEAN_SRC_PATH
  export LAKE_CACHE_DIR="$out/lake-cache" LAKE_ARTIFACT_CACHE=false MATHLIB_NO_CACHE_ON_UPDATE=1
  find "$v" -name '*.olean' -print > "$out/preexisting.txt"
  if [[ -s "$out/preexisting.txt" ]]; then
    echo "Existing Lean objects in the upstream tree. See $out/preexisting.txt" >&2
    exit 1
  fi
  lake --no-cache build "${targets[@]}"
  lake --no-cache env python3 "$here/audit_external.py" "$out/audit" > "$out/provenance.txt"
else
  lake build "${targets[@]}"
fi
lake --no-cache env bash "$here/compile-stage.sh" "$out"
lake --no-cache env bash "$here/check-passage.sh" "$out"
