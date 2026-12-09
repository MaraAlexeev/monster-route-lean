#!/usr/bin/env bash
# Run under the MoonshineCFSG Lake environment, after preparing all sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
compiler="$(lean --print-prefix)/bin/lean"
"$compiler" --version | grep -F '4.35.0-rc3'
export LEAN_PATH=$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep)))')
cd "$1"
out=$PWD
export LEAN_PATH="$out:${LEAN_PATH:?Run under lake env}"
while read -r m; do
  echo "Checking $m"
  opts=(-j1)
  case "$m" in
    Named03|Direct*|RegularMonster|MonsterGoal)
      opts+=(-DmaxSynthPendingDepth=3 -DsynthInstance.maxHeartbeats=250000 -DmaxHeartbeats=4000000);;
    Named0[12]|CurrentSharp|LogBatch*|GenusBatch*|Pentagon*|FivePointInputs|HexagonFinal|SimpleObjects)
      opts+=(-DmaxSynthPendingDepth=3);;
  esac
  "$compiler" "${opts[@]}" -o "$m.olean" "$m.lean" </dev/null > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  if grep -Eq 'sorryAx|uses .sorry.|error:' "$m.log"; then cat "$m.log"; exit 1; fi
done < order
python3 "$here/axiom_reports.py" Named01.log Named02.log CurrentSharp.log > current.txt
python3 "$here/axiom_reports.py" Named03.log Direct04.log Direct05.log Direct{11..19}.log RegularMonster.log > direct.txt
diff -u "$here/current-verification.txt" current.txt
diff -u "$here/direct-verification.txt" direct.txt
diff -u "$here/logarithmic-verification.txt" Direct20.log
diff -u "$here/all-turns-verification.txt" Direct21.log
diff -u "$here/monster-verification.txt" MonsterGoal.log
"$compiler" -j1 --run "$here/ReadDirect.lean" $(cat order) > imports.txt
python3 "$here/compare_imports.py" . imports.txt
cat MonsterGoal.log
