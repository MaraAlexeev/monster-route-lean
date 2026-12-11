# SPDX-License-Identifier: Apache-2.0
"""Degree seven from the symmetric character dimension. No 14-vertex graph needed."""
from independent_hexagon import (tree, trace, cycle, inner, projection, norm_sq,
                                 on_axis, n, b, Q)
from molien import mean, sym

def seven():
    forest=[
        tree((1,2,3))+[(-4,-5),(-6,-7)],
        tree((1,2),(3,),(4,5))+[(-6,-7)],
        tree((1,2),(3,4))+[(2,-5),(2,-6),(2,-7)],
        tree((1,2),(3,),(4,),(5,),(6,7)),
        [(0,1),(0,2),(0,3),(1,4),(1,-1),(4,-2),(4,-3),
         (2,-4),(2,-5),(3,-6),(3,-7)]
    ]
    fork = cycle(list(range(6))) + [(i,-i-1) for i in range(5)]+[(5,6),(6,-6),(6,-7)]
    ring = cycle(list(range(7))) + [(i,-i-1) for i in range(7)]
    return forest, fork, ring

if __name__=="__main__":
    assert mean(sym[7]) == 6
    forest, fork, ring = seven()
    G=[[inner(7,f,g) for g in forest] for f in forest]
    assert G==list(map(list,zip(*G)))
    v=[on_axis(f)[0] for f in forest]
    c,r=projection(G,v,norm_sq(7))
    print("Orthogonal projection onto five forests:",*c)
    print("Squared distance",r,"relative",float(r/norm_sq(7)))
    assert r>0
    for tag,diagram,value in [("hexagon with one fork",fork,b*trace(6)),("heptagon",ring,trace(7))]:
        w=[inner(7,f,diagram) for f in forest]
        a,_=projection(G,w,Q(0))
        t=value-sum(i*j for i,j in zip(c,w))
        print(tag,"pairing with residual",t)
        if not t:continue
        alpha=r/t
        coeffs=[u-alpha*y for u,y in zip(c,a)]+[alpha]
        assert sum(i*j for i,j in zip(coeffs,v+[value]))==norm_sq(7)
        print("Seventh moment coefficients",*coeffs)
