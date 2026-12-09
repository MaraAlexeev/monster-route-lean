"""Check the eigenvector argument without the later central-charge-one application."""
import hashlib, re, sys
from pathlib import Path

root, ordinary, genus, dest = map(Path, sys.argv[1:])
owners = {}
files = {}
for manifest in [ordinary,genus]:
    for line in manifest.read_text().splitlines():
        group,m,digest = line.split()
        assert m not in owners
        owners[m] = group
        raw = (root/(m.replace(".","/")+".lean")).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==digest,m
        if manifest == genus:
            files.setdefault(group,[]).append((m,raw.decode()))

def clean(s):
    comment = r"/-(?:(?!/-|-/)[\s\S])*-/"
    while re.search(comment,s):
        s = re.sub(comment," ",s)
    return re.sub(r"(?m)--.*","",s)

seen = {m for m,g in owners.items() if g not in files}
for g,group in files.items():
    imports,bodies = set(),[]
    for m,s in group:
        if m == "VOA.Huang.VerlindeTransportHeadline":
            # Retain the full transport namespace. Only the application
            # after it uses MainVerlindeEigen and the classification examples.
            s,sep,tail = s.partition("\nnamespace VOA.Classification.COne\n")
            assert sep and s.strip().endswith("end VOA.Huang.VerlindeTransport")
            s = s.replace("import VOA.Classification.COne.MainVerlindeEigen\n","")
        for dep in re.findall(r"(?m)^import (\S+)$",s):
            if dep in owners:
                assert dep in seen,(m,dep)
                if owners[dep]!=g:
                    imports.add(owners[dep])
            else:
                imports.add(dep)
        seen.add(m)
        s = re.sub(r"(?m)^import .*\n","",s).strip()
        if m == "VOA.Huang.GenusOneWardSeries":
            s = s.replace("Finset.antidiagonal ", "Finset.HasAntidiagonal.antidiagonal ")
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
        if any(m=="VOA.Huang.GenusOneG1fSeparation" for m,_ in group):
            print("\n#print axioms VOA.Huang.GenusOneG1f.fusionEigenInput_holds",file=f)
