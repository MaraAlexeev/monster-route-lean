"""Extract and check all Lean axiom reports, even among #check output."""
from pathlib import Path
import re,sys

allowed = {"propext","Classical.choice","Quot.sound"}
pattern = re.compile(r"(?m)^'([^'\n]+)' depends on axioms: \[([^\]]*)\]")
total = 0
for name in sys.argv[1:]:
    text = Path(name).read_text()
    if re.search(r"(?m)error[:(]|sorryAx|uses .sorry.",text):
        raise SystemExit(f"Failed check in {name}")
    reports = pattern.findall(text)
    if len(reports) != text.count("depends on axioms:"):
        raise SystemExit(f"Unparsed report in {name}")
    for theorem,raw in reports:
        deps = raw.split(",")
        if not {s.strip() for s in deps} <= allowed:
            raise SystemExit(f"Unexpected dependencies of {theorem}: {raw}")
        print(theorem,*(s.strip() for s in deps))
        total += 1
if not total:
    raise SystemExit("No axiom reports")
