"""Emit the grouped Lean input into a private output directory."""
from pathlib import Path
import argparse

here = Path(__file__).resolve().parent
parts = ["AxisGeneration", "SpinAction", "SpinAdjoint",
         "ActualCompact", "ActualAxis", "ActualLift"]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
args = parser.parse_args()
imports, bodies = [], []
for i, name in enumerate(parts):
    source = (here / f"{name}.lean").read_text()
    body = []
    for line in source.splitlines():
        if line.startswith("import "):
            target = line.split()[1]
            if target in parts:
                if target not in parts[:i]:
                    raise ValueError(f"Out of order import {target} in {name}")
            elif target not in imports:
                imports.append(target)
        else:
            body.append(line)
    bodies.extend(["", f"/- From {name}.lean -/", *body])
content = [*("import " + m for m in imports), *bodies, ""]
(args.output / "ExactGroupCheck.lean").write_text("\n".join(content))
