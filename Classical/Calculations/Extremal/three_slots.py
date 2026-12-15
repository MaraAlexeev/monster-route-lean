# SPDX-License-Identifier: Apache-2.0
from itertools import combinations, permutations
from math import isqrt
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"AxisMoments"))
from ordered_six import (diagrams, parse, symmetries, label, close, prime, eliminate, mean, chi)

def layered(g,k,a,limit=2):
    """Can we pass at most three wires between layers of at most two vertices?"""
    assert all(sum(v==i for e in g for v in e)==1 for i in range(-k,0))
    assert all(sum(v==i for e in g for v in e)==3 for i in {v for e in g for v in e if v>=0})
    # inputs numbered -1,...,-a, outputs -a-1,...,-k.
    vertices=frozenset(i for edge in g for i in edge if i>=0)
    @lru_cache(None)
    def step(pending):
        def rhs(i): return i in pending or i < -a
        if sum(rhs(i)!=rhs(j) for i,j in g)>3: return False
        if not pending: return True
        return any(step(pending.difference(group)) for m in range(1,limit+1)
                   for group in combinations(sorted(pending),m))
    return step(vertices)

def graphs(k):
    words=sorted(diagrams(k)) + (['R(xx)xxxx'] if k==6 else (['Rxxxxx'] if k==5 else []))
    for w in words:
        g,_,_=parse(w)
        H=symmetries(w)
        seen=set()
        for p in permutations(range(k)):
            if p in seen:continue
            for h in H:seen.add(tuple(p[i] for i in h))
            yield label(g,[-1-i for i in p])

def gram(lst,k):
    G=[]
    for i,g in enumerate(lst):
        left=label(g,range(30,30+k))
        vals=[close(left+label(h,range(30,30+k),10))%prime for h in lst[:i+1]]
        G.append(vals+[0]*(len(lst)-len(vals)))
        for j in range(i):G[j][i]=vals[j]
    return G

def cost(g):
    return len({i for e in g for i in e if i>=0})

def star(p):
    # Three mixed pairs around a central cubic. Each arm costs one vertex.
    return [(0,i+1) for i in range(3)]+[(i+1,-i-1) for i in range(3)]+[
           (i+1,-4-p[i]) for i in range(3)]

if __name__ == "__main__":
    assert __debug__ and prime==1000003
    assert all(prime%j for j in range(2,isqrt(prime)+1))
    assert (mean([x for x in chi]),mean([1 for x in chi]))==(0,1)
    for k,multiplicity in enumerate([1,1,6,26,196],2):
        a=k//2
        G=[g for g in graphs(k) if layered(g,k,a)]
        assert max(map(cost,G))<=6
        extra=[star(p) for p in permutations(range(3))] if k==6 else []
        M=gram(G+extra,k)
        r=eliminate([row[:len(G)] for row in M[:len(G)]])
        full=eliminate(M)
        print(k,'slots, layered count',len(G),'rank mod prime',r,
              'with stars',full,'character bound',multiplicity,flush=True)
        assert full==mean([x**k for x in chi])==multiplicity
        if k==6:
            assert r==195 and len(G)==331
        if k==4:
            assert all(layered(g,4,1) for g in G)
    print('All span certificates passed.')
