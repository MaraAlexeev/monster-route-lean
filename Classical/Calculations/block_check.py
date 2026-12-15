# SPDX-License-Identifier: Apache-2.0
"""Check the formula in Frame §5 by exact comparison with the Jordan product."""
from fractions import Fraction as Q
from itertools import combinations

def dot(a,b): return sum(x*y for v,w in zip(a,b) for x,y in zip(v,w))
def add(a,b): return tuple(tuple(x+y for x,y in zip(v,w)) for v,w in zip(a,b))
def mul(a,b): return tuple(tuple(sum(i*j for i,j in zip(v,w)) for w in zip(*b)) for v in a)
def product(a,b): return add(mul(a,b),mul(b,a))
def edge(i,j):
    return tuple(tuple(int((u,v)==(i,j)) for v in range(12)) for u in range(12))
def embed(a):
    z=(0,)*12
    return tuple(z+v for v in a)+tuple(v+z for v in zip(*a))
def rot(a,b):
    return tuple(tuple(Q(3*x+4*y,5) for x,y in zip(v,w)) for v,w in zip(a,b))
def test(data):
    d=len(data)
    assert all(dot(x,y)==int(i==j) for i,x in enumerate(data) for j,y in enumerate(data))
    big=list(map(embed,data))
    sq=[product(a,a) for a in big]
    D=0
    for i,j in combinations(range(d),2):
        p=product(big[i],big[j])
        D+=Q(dot(sq[i],sq[j])-dot(p,p),2)
    p={}
    for a in data:
        cells=[(i,j,v) for i,row in enumerate(a) for j,v in enumerate(row) if v]
        for i,j,x in cells:
            for k,l,y in cells:
                ijkl=i,j,k,l
                p[ijkl]=p.get(ijkl,0)+x*y
    N=range(12)
    R=sum((sum(p.get((i,b,j,b),0) for b in N)-Q(d,12)*(i==j))**2 for i in N for j in N)
    C=sum((sum(p.get((a,i,a,j),0) for a in N)-Q(d,12)*(i==j))**2 for i in N for j in N)
    keys=set(p)|{(i,l,k,j) for i,j,k,l in p}
    diff=sum((p.get((i,j,k,l),0)-p.get((i,l,k,j),0))**2 for i,j,k,l in keys)
    assert D==Q(d*d,12)-d+Q(R+C+diff,2)
    print('dimension',d,'gap sum',D,'squares',R,C,diff)
    return D

cycle=[edge(i,(i+h)%12) for i in range(12) for h in (0,1)]
assert test(cycle)==24
assert test([rot(cycle[0],edge(3,7))]+cycle[1:])>24
assert test(cycle[::2])==0
