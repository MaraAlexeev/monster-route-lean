"""Audit an isolated source build. Run from MoonshineCFSG under lake env.

This checks provenance and imports. Lean checks the proofs. The initial
empty build directories and disabled caches must be established separately.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("Usage: lake env python3 audit_external.py OUTPUT_DIRECTORY")
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
moon = Path.cwd().resolve()
voa = moon.parent
packages = voa / ".lake/packages"

def check(condition, detail):
    if not condition:
        raise SystemExit(str(detail))

def run(*cmd):
    return subprocess.check_output(cmd, text=True).strip()

def git(root, *args):
    return run("git", "-C", root, *args)

# On a case-insensitive volume Git cannot represent these two pairs.
# Allow the discrepancy only if none of their readers was compiled.
base = "CFSG/Certificates/Kernel/BabyMonster/"
collisions = {base + p for p in ("Fu/data/W.bin", "Fu/data/w.bin",
                                "Max2/data/R4.bin", "Max2/data/r4.bin")}
roots = {"VOA": voa, "MoonshineCFSG": moon}
changed = set()
for pkg in json.loads((moon / "lake-manifest.json").read_text())["packages"]:
    if pkg["type"] == "path":
        check(pkg["name"] == "VOA" and (moon / pkg["dir"]).resolve() == voa, pkg)
        continue
    root = packages / pkg["name"]
    roots[pkg["name"]] = root
    check(git(root, "rev-parse", "HEAD") == pkg["rev"], root)
    dirty = set(git(root, "diff", "--name-only", "HEAD").splitlines())
    check(not dirty or (pkg["name"] == "cfsg" and dirty <= collisions), (root, dirty))
    changed.update(dirty)
    print(pkg["name"], pkg["rev"], flush=True)

toolchain = Path(run("lean", "--print-prefix")).resolve() / "lib/lean"
libs = {p / ".lake/build/lib/lean": name for name, p in roots.items()}
paths = {Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)}
check(paths <= set(libs) | {toolchain}, ("foreign search path", paths - set(libs) - {toolchain}))
objects = {}
rows = []
for lib, package in libs.items():
    for obj in sorted(lib.rglob("*.olean")):
        module = ".".join(obj.relative_to(lib).with_suffix("").parts)
        check(module not in objects and not obj.is_symlink(), obj)
        trace = json.loads(obj.with_suffix(".trace").read_text())
        check(trace["synthetic"] is False, obj)
        sources = [Path(k).resolve() for k, _ in trace["inputs"] if k.endswith(".lean")]
        check(len(sources) == 1, (obj, sources))
        source, = sources
        relative = source.relative_to(roots[package])
        data = source.read_bytes()
        if changed and package == "cfsg":
            for c in collisions:
                check(c.encode() not in data, ("case-sensitive input", source, c))
        objects[module] = package
        rows.append(f"{module} {package} {relative} {sha256(data).hexdigest()}")
check(objects, "No compiled dependencies found")
names = sorted(objects)
imports = {}
for i in range(0, len(names), 180):
    batch = names[i:i+180]
    text = run("lean", "-j1", "--run", here / "ReadDirect.lean", *batch)
    for line in text.splitlines():
        m, *ds = line.split()
        check(m in batch and m not in imports, m)
        imports[m] = ds
check(imports.keys() == objects.keys(), "Incomplete metadata")
pending = (here / "external-imports.txt").read_text().splitlines()
seen = set()
while pending:
    m = pending.pop()
    if m in seen:
        continue
    seen.add(m)
    if m in imports:
        pending.extend(imports[m])
    else:
        check((toolchain / (m.replace(".", "/") + ".olean")).is_file(), ("missing", m))
for name in ("Fu.Data0", "Max2.Data2"):
    check(not changed or "CFSG.Certificates.Kernel.BabyMonster." + name not in objects, name)
for file, lines in [
    ("external-sources.txt", sorted(rows)),
    ("external-closure.txt", sorted(seen)),
    ("external-edges.txt", [" ".join([m, *imports[m]]) for m in names]),
]:
    body = "".join(x + "\n" for x in lines).encode()
    (out / file).write_bytes(body)
    print(file, len(lines), sha256(body).hexdigest())
print("Tracked differences", sorted(changed))
print("Compiled", sorted(Counter(objects.values()).items()))
print("Reached", sorted(Counter(objects.get(m, "toolchain boundary") for m in seen).items()))
