"""Select the prime argument. All inputs have already passed the named assembler's hash checks."""
from pathlib import Path
import re,sys

src,route,out = map(Path,sys.argv[1:])
def read(n):
    return (src/f"Named{n:02}.lean").read_text()
def imports(s):
    return set(re.findall(r"(?m)^import (\S+)$",s))
def redirect(m):
    if not re.fullmatch("Named[0-9]+",m):return m
    n=int(m[5:])
    if n<=3:return m
    if n<=10:return "Direct05"
    return f"Direct{n:02}"
def save(n,deps,body):
    p=out/f"Direct{n:02}.lean"
    p.write_text("".join("import "+m+"\n" for m in sorted(deps))+"\n"+body.strip()+"\n")
def full(n,m):
    a=read(n).split("\n-- "+m+"\nsection\n",1)[1]
    b=re.split(r"\n-- [A-Za-z0-9_]+\nsection\n",a,1)[0]
    return "-- "+m+"\nsection\n"+b.strip()
def part(m,*ranges):
    rows=(route/(m+".lean")).read_text().splitlines()
    s="\n".join(line for a,b in ranges for line in rows[a-1:b] if not line.startswith("import "))
    ns=re.findall(r"(?m)^namespace (\S+)",s)
    assert len(ns)==1 and s.count("noncomputable section")==1,m
    s=s.replace("open Reflection Involutions Quartic Gluing","open Reflection Involutions Quartic")
    return "-- "+m+"\nsection\n"+s.strip()+"\nend "+ns[0]+"\nend\nend"
(out/"Direct04.lean").write_text(read(4).split("-- IntegerAngles\n",1)[0])
early=read(5)+read(6)+read(7)+read(8)+read(9)+read(10)
def take(m):
    return full(next(k for k in range(5,11) if "\n-- "+m+"\nsection\n" in read(k)),m)
blocks=[
    part("ChargedCopies",(1,22)),take("FixedRestriction"),take("PrimePaths"),
    part("GluingRoute",(1,29)),part("OneTurn",(1,43)),
    take("CentralizerLift"),take("CoprimeLift"),
    part("PartialExtension",(1,15),(37,49)),part("OddCommon",(1,20)),take("MixedEnergy"),
    part("MixedRoute",(1,42)),take("MixedAdmissible"),take("PrimeDescent"),take("CyclicDescent"),
    take("FixedPowerModule"),take("HorizontalOperator"),take("ZeroTwist"),
    part("ProjectedReturns",(1,15),(25,35)),part("OriginalRow",(1,36)),take("FaithfulVector")]
save(5,{m for m in imports(early) if not m.startswith("Named")}|{"Direct04"},"\n\n".join(blocks))
for n in range(11,22):
    if not (src/f"Named{n:02}.lean").exists():continue
    s=read(n)
    b=re.sub(r"(?m)^import .*\n","",s)
    if n==15:
        b=full(15,"GoalFromSeries")+"\n\n"+part("UngradedInput",(1,23))
    if n==16:
        # The later ungraded corollary asks for an independent presentation.
        start=b.index("\ntheorem ungraded_of_tensor ")
        end=b.index("\nend MonsterRoute.Canonical.Quartic",start)
        b=b[:start]+b[end:]
    save(n,{redirect(m) for m in imports(s)},b)
