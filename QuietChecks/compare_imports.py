"""Compare compiled direct import names with the complete staged source graph."""
from pathlib import Path
import re,sys

src,report=map(Path,sys.argv[1:])
order=(src/"order").read_text().splitlines()
records=report.read_text().splitlines()
assert len(records)==len(order)
for m,line in zip(order,records):
    name,*deps=line.split()
    assert name==m
    imports=set(re.findall(r"(?m)^import (\S+)",(src/(m+".lean")).read_text()))
    actual=set(deps)-{"Init"}
    assert actual==imports,(m,actual-imports,imports-actual)
print(f"Matched direct import names for {len(order)} compiled modules, excluding implicit Init.")
