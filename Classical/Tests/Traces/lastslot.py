# SPDX-License-Identifier: Apache-2.0
"""Exercise every skew difference on one of the three coordinate pairs."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'AxisMoments'))
from six_indices import witnesses, sym, permute, triangle, dot, rank, canonical, sextic
from ordered_six import six_diagrams
from itertools import product

def size(rows):
    return rank([[dot(x,y) for x in rows] for y in rows])

def differences(graphs):
    # Cyclic symmetry lets us test just the last pair.
    pairs=set()
    for g in graphs:
        i,j=sorted((sym(g),sym(permute(g,(0,1,2,3,5,4)))))
        if i!=j:
            pairs.add((i,j))
    return [[(1,g),(-1,h)] for g,h in sorted(pairs)]

base=witnesses()+[[(1,d)] for d in sorted({sym(triangle(t)) for t in product(range(6),repeat=3)}) if d]
mixed=[(1,sym(permute(sextic[2],(0,2,5,1,3,4))))]
graphs=[canonical(tuple(g)) for g in six_diagrams()]
full=differences(graphs)
assert len(graphs)==415 and len(full)==103
result=[size(base),size(base+full),size(base+full+[mixed])]
assert result==[51,58,59]
print('Six-index comparison ranks',result)
