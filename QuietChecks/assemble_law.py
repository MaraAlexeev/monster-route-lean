"""Compile the subdivision correspondence over the complete tensor dependencies."""
from pathlib import Path
import re, hashlib, sys

src, out = map(Path, sys.argv[1:])
mods = ["HuangTests", "HuangAgreement", "HuangModules", "HuangCorrespondence"]
with out.open("x") as f:
    print("import OrdinaryTensor\nimport SimpleObjects\n", file=f)
    for m in mods:
        data = (src/(m+".lean")).read_bytes()
        print(m,hashlib.sha256(data).hexdigest())
        text = data.decode()
        deps = set(re.findall(r"(?m)^import (\S+)$",text))
        assert deps <= set(mods) | {"OrdinaryTensor","VOA.Huang.TensorCatEvaluation",
          "VOA.Huang.TensorCatCoherence","VOA.Huang.RepPackagingSimples",
          "VOA.Huang.BraidRibbonBraiding"}
        print(re.sub(r"(?m)^import .*\n","",text).strip()+"\nend\n",file=f)
