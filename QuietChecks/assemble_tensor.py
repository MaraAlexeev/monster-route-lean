"""Batch eight complete upstream files to avoid repeated import costs."""
from pathlib import Path
import hashlib
import re
import sys

src, out = map(Path, sys.argv[1:])
names = """TensorCatSkewUnit BraidRibbonBraiding TensorCatGenerators
TensorCatReassociation TensorCatCoherence AssocConverseUniqueness
TensorCatFourPoint TensorCatEvaluation""".split()
imports, bodies, seen = set(), [], set()
for name in names:
    p = src / "VOA" / "Huang" / (name + ".lean")
    data = p.read_bytes()
    print(name, hashlib.sha256(data).hexdigest())
    text = data.decode()
    for dep in re.findall(r"(?m)^import (\S+)$", text):
        if dep in {"VOA.Huang." + n for n in names}:
            assert dep in seen
        else:
            imports.add(dep)
    seen.add("VOA.Huang." + name)
    body = re.sub(r"(?m)^import .*\n", "", text).strip()
    if "noncomputable section" not in body:
        body = "section\n" + body
    bodies.append("-- " + name + "\n" + body + "\nend")
with out.open("x") as f:
    for dep in sorted(imports):
        print("import", dep, file=f)
    print("\n" + "\n\n".join(bodies), file=f)
