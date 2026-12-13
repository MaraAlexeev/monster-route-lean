# SPDX-License-Identifier: Apache-2.0
"""Audit of two possible six-slot restrictions. Run with PYTHONPATH pointing to
Classical/AxisMoments in the directory with CTblLib ctomonst.tbl.
This reuses six_indices.py conventions, including the sqrt(3) scaling.
"""
from itertools import permutations,product
from six_indices import (sym,fold,canonical,permute,rename,triangle,sextic,
                        dot,rank,witnesses)

def five():
    # A five-leaf tree, an edge-plus-tripod but omitting the pentagon.
    x=[(-1,0),(-2,0),(0,1),(1,-3),(1,2),(-4,2),(-5,2)]
    y=[(-1,0),(-2,0),(-3,0),(-4,-5)]

    return sorted({canonical(permute(d,p)) for d in (x,y) for p in permutations(range(5))})

def extra(graph):
    # mu(a,b,c,d,e,f) = tr(G_ab G_cd G_ef) = tr((A_a A_b^t A_c) (...))
    # The a,b legs form one cubic to t, project t,c onto J, feed d,e,f
    # and both projected indices into arbitrary five-end diagrams.
    ff,aa,bb,cc,dd,ee=range(-1,-7,-1)
    terms=[]
    for sign,a,b in [(1,0,1),(-1,1,0)]:
        labels=[10+a,10+b,cc,dd,ee]
        for add in [[(10,14),(11,bb)],[(10,12),(11,13),(12,13),(12,14),(13,bb)]]:
            s,img=fold(list(rename(graph,labels))+add+[(14,ff),(14,aa)])
            terms.append((sign*s,sym(img)))
    return terms

triangles=sorted({sym(triangle(t)) for t in product(range(6),repeat=3)})
mixed=sym(permute(sextic[2],(0,2,5,1,3,4)))
rows=witnesses()+[[(1,d)] for d in triangles if d]
a=len(rows)
rows += [extra(d) for d in five()]
b=len(rows)
rows += [[(1,mixed)]]
mat=[[dot(x,y) for y in rows] for x in rows]
assert mat==[list(r) for r in zip(*mat)]
result=[rank([x[:n] for x in mat[:n]]) for n in (a,b,b+1)]
print("known; with J on B A; with mixed test",result)
assert result==[51,51,52]
