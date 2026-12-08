"""Combine just the reflection lemmas needed on top of subdivision's PrimeCheck."""
from pathlib import Path
import hashlib
import re
import sys

src, dest = map(Path, sys.argv[1:])
imports = {"PrimeCheck"}
bodies = {}
def add(name):
    if name in bodies:
        return
    if not name.startswith("Mirror"):
        if name != "PrimeCopies":  # already defined inside PrimeCheck
            imports.add(name)
        return
    body = (src / (name + ".lean")).read_bytes()
    print(name, hashlib.sha256(body).hexdigest())
    lines = []
    for line in body.decode().splitlines():
        match = re.fullmatch(r"import (\S+)", line)
        if match:
            add(match[1])
        else:
            lines.append(line)
    bodies[name] = "\n".join(lines)

add("MirrorResult")
add("MirrorSupports")
with dest.open("x") as out:
    for dep in sorted(imports):
        print("import", dep, file=out)
    for body in bodies.values():
        print(body, file=out)
