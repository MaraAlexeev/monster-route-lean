"""Stage a private copy with just the imports shared by the CFSG mirror redirected."""

from pathlib import Path
import shutil
import sys

src = Path(__file__).resolve().parents[1]
mirror, dest = map(Path, sys.argv[1:])
dest.mkdir(parents=True, exist_ok=False)
switches = {
    "FrameCover": "MoonshineLRLiftXi",
    "TraceFrame": "MoonshineCNGriessUntwistedBasis",
    "InvariantPairs": "MoonshineLRCommutantFinal",
}
for path in sorted([*src.parent.glob("*.lean"), *src.glob("*.lean")]):
    if path.stem in switches:
        module = switches.pop(path.stem)
        old = f"import VOA.Moonshine.{module}\n"
        new = f"import MoonshineCFSG.{module}\n"
        lines = path.read_text().splitlines(keepends=True)
        if lines.count(old) != 1 or not (mirror / f"{module}.lean").is_file():
            raise SystemExit(f"Missing expected import or upstream mirror for {module}")
        lines[lines.index(old)] = new
        (dest / path.name).write_text("".join(lines))
        print(f"{path.name} uses {new.strip()}")
    else:
        shutil.copyfile(path, dest / path.name)
if switches:
    raise SystemExit(f"Missing local modules {sorted(switches)}")
shutil.copyfile(src / "Bridge/WithGeneration.lean", dest / "WithGeneration.lean")
