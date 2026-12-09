"""Regenerate and hash the entire local dependency closure of the two route checks."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without Python optimization so all input checks are enabled")
here = Path(__file__).resolve().parent
route = here.parent
v,sub,mirror,out = (Path(x).resolve() for x in sys.argv[1:])
out.mkdir(parents=True,exist_ok=False)
joint = out/"joint"
named = out/"named"

def run(tool,*args):
    subprocess.run([sys.executable,here/tool,*args],cwd=out,check=True)

def text(root,m):
    return (root/(m+".lean")).read_text()

def write(m,s):
    (out/(m+".lean")).write_text(s)

# The companion projects provide the group argument. Verify their two
# source generators against the recorded revision before running them.
a,b = sub/"GroupChecks",mirror/"GroupChecks"
for f,digest in [(a/"check-ordinary.py","bae2e5c5542d3e9c40b01ef8937fae7766437e749ed381396eb5fec05683eddf"),
                 (b/"combined.py","2b45aa6630465d4df24ace97f22685e27a35ad9040db0166915b48cf2b2f3959")]:
    if hashlib.sha256(f.read_bytes()).hexdigest()!=digest:
        raise SystemExit("Different generator: "+str(f))
    subprocess.run([sys.executable,f,out],cwd=f.parent,check=True)
for folder,m in [(b,"AxisClass"),(b,"SpinCompact"),(a,"IsingSign")]:
    write(m,text(folder,m))

run("prepare_joint.py",sub/"VOAProof",mirror/"VOAProof",joint)
run("assemble_tensor.py",v,out/"SeriesTensor.lean")
run("assemble_ordinary.py",v,here/"ordinary-sources.txt",out)
run("assemble_genus.py",v,here/"ordinary-sources.txt",here/"genus-sources.txt",out)
run("assemble_log.py",v,here/"ordinary-sources.txt",here/"genus-sources.txt",here/"log-sources.txt",out)
named.mkdir()
run("assemble_named.py",here/"route-sources.txt",named,route/"VOAProof",here,sub/"VOAProof",joint)
for m in ["Named01","Named02","Named03"]:
    write(m,text(named,m))
run("select_prime.py",named,route/"VOAProof",out)

def adapter(src,dst,changes):
    s = text(here,src)
    for old,new in changes.items():
        token = "import "+old+"\n"
        assert s.count(token)==1,(src,old)
        s = s.replace(token,"import "+new+"\n" if new else "")
    write(dst,s)

gen = text(route/"VOAProof/Bridge","WithGeneration").splitlines(keepends=True)
axes = text(here,"SharpFromAxes").splitlines(keepends=True)
assert gen[0]=="import InversionUnique\n" and axes[:2]==["import WithGeneration\n","import ActualLift\n"]
write("CurrentSharp","import Named02\n"+gen[1]+"import ExactGroupCheck\n"+"".join(gen[2:]+axes[2:]))
eigen = {"VOA.Huang.GenusOneG1fSeparation":"GenusBatch10"}
adapter("RegularMonster","RegularMonster",dict(eigen,UseOrdinary="Direct18",SharpFromAxes="CurrentSharp"))
adapter("UseLogarithmic","Direct20",{
    "RegularUnit":"Direct19","CyclicDescent":"Direct05",
    "VOA.Classification.COne.McRaeO5bMain":"LogBatch20",
    "VOA.Classification.COne.McRaeO7Main":None,
    "VOA.Classification.COne.McRaeM2TensorEvaluation":"LogBatch05",
    "VOA.Huang.SchurWeylDLMProofFinGen":None})
adapter("AllTurns","Direct21",dict(eigen,UseOrdinary="Direct18",UseLogarithmic="Direct20"))
adapter("MonsterGoal","MonsterGoal",{"AllTurns":"Direct21","SharpFromAxes":"CurrentSharp"})

roots = {"monster-route-lean":route,"monster-route-lean/VOAProof":route/"VOAProof",
         "monster-multiplication/VOAProof":sub/"VOAProof"}
rows = [line.split() for line in (here/"full-sources.txt").read_text().splitlines()]
local = {m for _,m,_ in rows}
seen,external = set(),set()
for kind,m,digest in rows:
    p=out/(m+".lean")
    if kind!="generated":
        shutil.copyfile(roots[kind]/p.name,p)
    if hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
        raise SystemExit("Different source for "+m)
    deps=set(re.findall(r"(?m)^import (\S+)",p.read_text()))
    assert m not in seen and (deps & local)<=seen,(m,(deps & local)-seen)
    external.update(deps-local)
    seen.add(m)
assert external==set((here/"external-imports.txt").read_text().splitlines())
assert rows[-1][1]=="MonsterGoal"
(out/"order").write_text("".join(m+"\n" for _,m,_ in rows))
print(f"Matched {len(seen)} local sources and {len(external)} direct external imports in {out}")
