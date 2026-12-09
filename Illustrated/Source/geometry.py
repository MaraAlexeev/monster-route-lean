"""Exact finite geometry for the manuscript. Only the final plane projection uses floats."""
from itertools import combinations, product, permutations
from math import cos, sin, pi, tau
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def roots():
    # Double every coordinate. Squared root length becomes 8.
    R = {x for x in product((-1,1),repeat=8) if sum(x)%4==0}
    for i,j in combinations(range(8),2):
        for a,b in product((-2,2),repeat=2):
            v=[0]*8
            v[i],v[j]=a,b
            R.add(tuple(v))
    assert len(R)==240 and all(dot(r,r)==8 for r in R)
    return sorted(R)

def diagram():
    R=roots()
    simple=[(1,-1,-1,-1,-1,-1,-1,1),(2,2,0,0,0,0,0,0)]
    for i in range(6):
        simple.append(tuple(-2 if j==i else 2 if j==i+1 else 0 for j in range(8)))
    highest=tuple(sum(m*r[i] for m,r in zip([2,3,4,6,5,4,3,2],simple)) for i in range(8))
    assert highest in R and all(dot(r,highest)>=0 for r in simple)
    # Display order of the affine diagram: eight nodes in a chain, then the branch.
    aff=[tuple(-x for x in highest)]+[simple[i] for i in [7,6,5,4,3,2,0,1]]
    assert [(i,j) for i,j in combinations(range(9),2) if dot(aff[i],aff[j])!=0]==sorted([(i,i+1) for i in range(7)]+[(5,8)])
    assert all(sum(m*r[i] for m,r in zip(MARKS,aff))==0 for i in range(8))
    def turn(v):
        for a in simple:
            t=dot(v,a)
            assert t%4==0
            v=tuple(x-(t//4)*y for x,y in zip(v,a))
        return v
    # A discrete Fourier component of the Coxeter action gives a complex coordinate.
    seed=(1,3,5,7,11,13,17,19)
    z={}
    for v in R:
        w=v
        u=0j
        for i in range(30):
            a=tau*i/30
            u+=dot(seed,w)*complex(cos(a),sin(a))
            w=turn(w)
            assert (w==v)==(i==29)
        z[v]=u
    scale=max(abs(v) for v in z.values())
    z={k:228*v/scale for k,v in z.items()}
    rotation=max(z.values(),key=abs)/228
    z={k:v/rotation for k,v in z.items()}
    radii=sorted(set(round(abs(v),5) for v in z.values()))
    assert len(radii)==8
    ring={k:radii.index(round(abs(v),5)) for k,v in z.items()}
    assert set(Counter(ring.values()).values())=={30}
    assert all(abs(z[turn(k)]-z[k]*complex(cos(tau/30),-sin(tau/30)))<1e-7 for k in R)
    xy={k:f'{240+v.real:.3f},{240+v.imag:.3f}' for k,v in z.items()}
    edges=defaultdict(list)
    for a,b in combinations(R,2):
        if dot(a,b)==4:
            edges[max(ring[a],ring[b])].append(f'M{xy[a]}L{xy[b]}')
    assert sum(map(len,edges.values()))==6720
    colors=['#ad5438','#c56d39','#b78437','#598778','#237678','#195b69','#174c60','#14394a']
    out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 480 480" width="480" height="480" role="img" aria-labelledby="t d"><title id="t">The 240 roots of E₈ in a Coxeter plane</title><desc id="d">Each ring consists of thirty roots in one Coxeter orbit. A segment joins two roots with inner product one in the original eight dimensions.</desc>']
    for i in reversed(range(8)):
        out.append(f'<path fill="none" stroke="{colors[i]}" stroke-width="0.59" stroke-opacity="0.29" d="{"".join(edges[i])}"/>')
    for r in R:
        x,y=xy[r].split(',')
        out.append(f'<circle cx="{x}" cy="{y}" r="2.15" stroke="#fffaf1" stroke-width=".55" fill="{colors[ring[r]]}"/>')
    (HERE/'figures'/'roots.svg').write_text('\n'.join(out+['</svg>'])+'\n')
    return [[list(map(float,xy[k].split(','))) for k in R if ring[k]==i] for i in range(8)]

MARKS=[1,2,3,4,5,6,4,2,3]
