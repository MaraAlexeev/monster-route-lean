"""Assemble the route against the same imports as the rational group proof."""
import hashlib, re, sys
from pathlib import Path

manifest, dest, *roots = map(Path,sys.argv[1:])
def clean(s):
    comment = r"/-(?:(?!/-|-/)[\s\S])*-/"
    while re.search(comment,s):
        s = re.sub(comment," ",s)
    return re.sub(r"(?m)--.*","",s)


switches = {"TraceFrame":"MoonshineCNGriessUntwistedBasis",
            "FrameCover":"MoonshineLRLiftXi","InvariantPairs":"MoonshineLRCommutantFinal"}
owners = {}
groups = {}
for line in manifest.read_text().splitlines():
    group,m,digest = line.split()
    assert m not in owners
    owners[m] = group
    f = next((p/(m+".lean") for p in roots if (p/(m+".lean")).exists()),None)
    assert f and hashlib.sha256(f.read_bytes()).hexdigest()==digest,(m,f)
    s = f.read_text()
    if m in switches:
        old = "import VOA.Moonshine."+switches.pop(m)+"\n"
        assert s.count(old)==1
        s = s.replace(old,old.replace("VOA.Moonshine.","MoonshineCFSG."))
    groups.setdefault(group,[]).append((m,s))
assert not switches
seen = set()
for g,group in groups.items():
    imports,bodies = set(),[]
    for m,s in group:
        for dep in re.findall(r"(?m)^import (\S+)$",s):
            if dep in owners:
                assert dep in seen,(m,dep)
                if owners[dep]!=g:
                    imports.add(owners[dep])
            else:
                imports.add(dep)
        seen.add(m)
        s = re.sub(r"(?m)^import .*\n","",s).strip()
        c = clean(s)
        assert not re.search(r"(?m)^\s*(?:import |axiom |opaque )|\b(?:sorry|admit)\b",c),m
        extra = len(re.findall(r"(?m)^(?:noncomputable )?section(?: .*|)$|^namespace ",c))
        extra -= len(re.findall(r"(?m)^end(?: .*|)$",c))
        assert extra in [0,1],m
        bodies.append("-- "+m+"\nsection\n"+s+"\nend"*(1+extra))
    with (dest/(g+".lean")).open("x") as f:
        for dep in sorted(imports):
            print("import",dep,file=f)
        print("\n"+"\n\n".join(bodies),file=f)
