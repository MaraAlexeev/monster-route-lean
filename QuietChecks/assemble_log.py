"""Check the general logarithmic applications, omitting unrelated classification corollaries."""
import hashlib, re, sys
from pathlib import Path

def select(m,s):
    n=m.split('.')[-1]
    def lines(a,b):
        return "\n".join(s.splitlines()[a-1:b])+"\n"
    c="VOA.Classification.COne."
    if n in {"McRaeM1Main","McRaeM2Exact","McRaeM2Main"}:
        # Each has a separate application to the tetrahedral model.
        start=s.index("\ntheorem cubicModel_")
        return s[:s.rindex("/--",0,start)]+s[s.index("\n\n",start)+2:]
    if n=="OrbMcRaeMain":
        return lines(1,86).replace("import "+c+"OrbTopZhu\n","")+"end "+c+"OrbMcRae\n"
    if n=="McRaeO5Split":
        return s.replace("import "+c+"McRaeO5Cyclic\n","")
    if n in {"McRaeO5Main","McRaeO6Main","McRaeO7Main"}:
        a={"McRaeO5Main":145,"McRaeO6Main":65,"McRaeO7Main":106}[n]
        t=lines(1,a)
        for k in ["OrbRat2Reduction","MainConverseB4"]:
            t=t.replace("import "+c+k+"\n","")
        return t+"end "+c+n[:-4]+"\n"
    if n=="OrbPos9Induction":
        return ("import VOA.Modules.ModuleRestrictOrd\nimport VOA.Huang.TensorCatUnit\n"+
                lines(14,25)+"end "+c+"OrbPos9\n")
    if n=="OrbPos9Algebra":
        return lines(1,22)+"end "+c+"OrbPos9\n"
    if n=="HKLRationalAssoc":
        return ("import VOA.Modules.ZhuVermaAnArchVhatSkew\nimport VOA.Huang.HKLRationalAssocSeries\n"
                "noncomputable section\nnamespace VOA.Huang.HKLRational\nopen VOA\n"+
                lines(58,70)+"end VOA.Huang.HKLRational\n")
    if n=="OrbPos9Associativity":
        return lines(1,21)+lines(24,30)+lines(68,133)+"end "+c+"OrbPos9.Assoc\n"
    return s

root, ordinary, genus, log, dest = map(Path, sys.argv[1:])
owners = {}
files = {}
for manifest in [ordinary,genus,log]:
    for line in manifest.read_text().splitlines():
        group,m,digest = line.split()
        assert m not in owners
        owners[m] = group
        raw = (root/(m.replace(".","/")+".lean")).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==digest,m
        if manifest == log:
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
        s = select(m,s)
        if m.endswith((".McRaeO4bAbstract",".McRaeO4cAbstract")):
            s = re.sub(r"(?<![.\w])tensorHom_def(?![\w'])","CategoryTheory.MonoidalCategory.tensorHom_def",s)
        if m == "VOA.Modules.LogTensorArBranches":
            s = s.replace("identityHom","branchIdentityHom")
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
