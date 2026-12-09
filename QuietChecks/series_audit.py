"""Check every printed dependency list, including multiline Lean output."""
from pathlib import Path
import re
import sys

for name in sys.argv[1:]:
    p = Path(name)
    raw = p.read_text()
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", raw)
    rest = re.sub(r"'([^']+)' depends on axioms: \[([^\]]*)\]", "", raw)
    if not reports or rest.strip():
        raise SystemExit(f"Unexpected output in {p}: {rest[:200]}")
    names = set()
    for theorem, deps in reports:
        if theorem in names or set(re.split(r",\s*", deps.strip())) - {
            "propext", "Classical.choice", "Quot.sound"
        }:
            raise SystemExit(f"Unexpected report for {theorem} in {p}")
        names.add(theorem)
    print(f"{p}: {len(names)} checked reports")
