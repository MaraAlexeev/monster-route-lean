"""Join the two checked reflection stages over one shared subdivision import."""
from pathlib import Path
import hashlib
import re
import sys

mirror, subdivision, dest = map(Path, sys.argv[1:])
sources = {}
late = set()


def visit(name):
    if name in sources:
        return
    if not (name.startswith("Mirror") or name in
            {"OrdinaryArrows", "OrdinaryNormalization", "PointedCocycle"}):
        return
    root = subdivision if name == "PointedCocycle" else mirror
    data = (root / (name + ".lean")).read_bytes()
    print(name, hashlib.sha256(data).hexdigest())
    text = data.decode()
    deps = re.findall(r"(?m)^import (\S+)$", text)
    for dep in deps:
        visit(dep)
    if name in {"MirrorHuangMaps", "PointedCocycle"} or late.intersection(deps):
        late.add(name)
    body = re.sub(r"(?m)^import .*\n", "", text).strip()
    if name == "MirrorIntegral":
        body += "\nend"
    sources[name] = deps, body


visit("MirrorResult")
visit("MirrorSupports")
core = set(sources)
visit("MirrorFromHuang")
visit("MirrorSubgroup")
for second, module in [(False, "SeriesCore"), (True, "SeriesNative")]:
    imports = {"SeriesCore" if second else "MirrorCore", "SignCheck"}
    bodies = []
    for name, (deps, body) in sources.items():
        if name in core or (name in late) != second:
            continue
        imports.update(d for d in deps if d not in sources and d != "PrimeCopies")
        bodies.append("-- " + name + "\n" + body)
    with (dest / (module + ".lean")).open("x") as out:
        for dep in sorted(imports):
            print("import", dep, file=out)
        print("\n" + "\n\n".join(bodies), file=out)
