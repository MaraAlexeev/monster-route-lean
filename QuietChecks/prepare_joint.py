"""Regenerate the seven joint inputs from the two companion checkouts."""
import hashlib, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent
sub, mirror, dest = (Path(x).resolve() for x in sys.argv[1:])
dest.mkdir(parents=True,exist_ok=False)
expected = {name:digest for _,name,digest in
            map(str.split,(here/"route-sources.txt").read_text().splitlines())}

# Same source order and section boundaries as subdivision's integration/prime-check.py.
groups = {
    "PrimeCheck": """Sum Grading Copies Rows Separate Positive Restriction Family Rotation Axis
        Application Spectrum CurrentInput Overlap Ordinary Boxes Detours Implementer FixedSeed
        ReadRows SpectrumRows Tables Extension Regular SimpleTables Presentation Products BareCopy
        RowPhases Lists PhaseSimple Horizontal Detect OrdinaryInput Type Unified NoVacuum Minimal
        Generator Powers Generators Canonical""",
    "BoxCheck":"Periods BoxSpace BoxArrows BoxGrading BoxBuild BoxIdeal BoxSimple BoxDivisors",
    "SignCheck":"Atoms Seen Evidence PowerSeen Need NeededRoute WitnessTables Diagonal Coherence",
}
replacements = {}
for unit,parts in groups.items():
    modules = ["Prime"+s for s in parts.split()]
    imports,body = [],[]
    for i,m in enumerate(modules):
        raw = (sub/(m+".lean")).read_text()
        body.append("-- FILE "+m)
        for line in raw.splitlines():
            if line.startswith("import "):
                name = line.split()[1]
                assert name not in modules[i:],name
                if name not in modules:
                    item = "import "+replacements.get(name,name)
                    if item not in imports:
                        imports.append(item)
            else:
                body.append(line)
        if "noncomputable section" in raw:
            body.append("end")
    (dest/(unit+".lean")).write_text("\n".join(imports+body)+"\n")
    replacements[modules[-1]]=unit

def assemble(script,*args):
    subprocess.run([sys.executable,here/script,*args],cwd=dest,check=True)

assemble("assemble_mirror.py",mirror,"MirrorCore.lean")
assemble("assemble_series.py",mirror,sub,dest)
assemble("assemble_law.py",sub,"OrdinaryLaw.lean")
native = (dest/"SeriesNative.lean").read_text()
native = native.replace("import VOA.Huang.BraidRibbonBraiding\n","import SeriesTensor\n")
native = native.replace("import VOA.Huang.TensorCatEvaluation\n","")
(dest/"SeriesNativeBatch.lean").write_text(native)
for m in [*groups,"MirrorCore","SeriesCore","OrdinaryLaw","SeriesNativeBatch"]:
    digest = hashlib.sha256((dest/(m+".lean")).read_bytes()).hexdigest()
    if digest!=expected[m]:
        raise SystemExit(f"Source mismatch in {m}: {digest}")
    print(f"Matched {m}")
