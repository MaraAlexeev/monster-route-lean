"""Combine complete LeanVOA files, retaining their declaration order within each file."""
from pathlib import Path
import hashlib
import re
import sys

v, manifest, dest = map(Path, sys.argv[1:])
owners = {}
inputs = {}
for line in manifest.read_text().splitlines():
    group, mod, want = line.split()
    raw = (v / (mod.replace(".", "/") + ".lean")).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == want, mod
    assert mod not in owners
    owners[mod] = group
    if group != "SeriesTensor":
        inputs.setdefault(group, []).append((mod,raw.decode()))
seen = {k for k,v in owners.items() if v=="SeriesTensor"}
for group, files in inputs.items():
    imports, bodies = set(), []
    for mod, text in files:
        for dep in re.findall(r"(?m)^import (\S+)$", text):
            if dep in owners:
                assert dep in seen, (mod,dep)
                if owners[dep] != group:
                    imports.add(owners[dep])
            else:
                imports.add(dep)
        seen.add(mod)
        body = re.sub(r"(?m)^import .*\n", "", text).strip()
        assert "noncomputable section" in body, mod
        if mod == "VOA.Huang.TensorCatFaithful":
            body = body.replace("noncomputable section", "noncomputable section\nset_option backward.isDefEq.respectTransparency false", 1)
        if mod in {"VOA.Huang.TannakianCategory","VOA.Huang.TannakianSymmetric"}:
            # The merged imports also expose a bicategory lemma of the same name.
            assert body.count("[tensorHom_def")==1
            body = body.replace("[tensorHom_def","[CategoryTheory.MonoidalCategory.tensorHom_def")
        if mod == "VOA.Huang.TannakianSymmetric":
            for lemma in ["leftUnitor_naturality","rightUnitor_naturality","unitors_equal"]:
                body = body.replace(lemma,"CategoryTheory.MonoidalCategory."+lemma)
        bodies.append("-- " + mod + "\n" + body + "\nend")
    with (dest / (group + ".lean")).open("x") as f:
        for dep in sorted(imports):
            print("import", dep, file=f)
        print("\n" + "\n\n".join(bodies), file=f)
