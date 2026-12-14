# SPDX-License-Identifier: Apache-2.0
"""Two polarized trace identities. Only the short-trace graph routines are used."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'../AxisMoments'))
from higher_graphs import close,calibrate

# Each row describes a forest, then two leaves to mark y (0-based) and their coefficient.
# Each tree joins two branches by a metric edge, or three branches by a cubic.
# A branch (u,v) means u*v, * means the next free leaf.
def terms(k,more=False):
    t='*'
    m=(t,t)
    p=(m,t)
    g=(t,t)
    f=(t,t,t)
    if k==6:
        rows=[
        ([f,f], '01 55/9 03 -55/9'),
        ([g,g,g], '01 77/27 02 -77/27'),
        ([(m,m),g], '01 61/9 02 -23/9 04 -76/9 45 38/9'),
        ([(m,m,m)], '01 6 02 -6'),
        ([(p,p)], '01 19/3 02 34/3 03 -53/3 05 34/3 25 -34/3')]
        trace=[-1,0,1]
        if more:
            rows=[
             ([f,f], '01 35/9 03 -35/9'),
             ([g,g,g], '01 125/27 02 -125/27'),
             ([(m,m),g], '01 160/9 02 -125/9 04 -70/9 45 35/9'),
             ([(p,p)], '01 34/3 03 1/3 05 -70/3 25 35/3')]
            trace=[-1,1,0]
    elif k==8:
        u=(p,t)
        v=(m,m)
        rows=[
        ([g,f,f],'01 17/9 02 -34/9 23 -22/3 25 83/9'),
        ([g,g,g,g],'01 250/81 02 -250/81'),
        ([(m,m,t),f],'01 25/2 02 50/9 04 -202/9 05 -41/3 45 202/9 56 -79/18'),
        ([(m,m),g,g], '01 877/27 02 -500/27 04 -754/27 45 541/27 46 -164/27'),
        ([g,(m,m,m)], '01 5 02 -10 23 2/9 24 43/9'),
        ([(p,p),g],'01 503/9 02 -758/9 03 320/9 05 -1010/9 06 122/9 25 316/3 26 -128/9 67 1/3'),
        ([(m,m),(m,m)],'01 44 02 -335/9 04 -61/9'),
        ([(p,p,m)],'01 51/2 02 -85/3 03 -12 05 -302/3 06 102 25 123 26 -117 67 15/2'),
        ([(u,u)],'01 -20/3 02 107/3 03 -137 04 -68/3 06 359/3 07 121/3 23 484/3 26 -113 27 -272/3 37 13'),
        ([(u,v)],'01 15 02 -47 03 23 04 -6 23 -46/3 24 187/3 34 -23/3 45 -85/3 46 4'),
        ([(v,v)],'02 7 04 -7')]
        trace=[-2,12,-30,20]
        for i,c in enumerate([-7,21,-21,7]):yield 'fork',(2,i+3),Q(c)
    else:
        assert k==7
        rows=[
        ([g,g,f], '01 -76/27 02 17/9 04 50/27 45 -25/27'),
        ([(m,m),f], '01 -259/36 02 22/3 04 -5/18 45 5/36'),
        ([g,(m,m,t)], '01 -13/18 02 10/3 06 -17/9 23 -125/18 24 13/3 26 17/9'),
        ([(p,p,t)], '01 -23/6 02 5/3 03 -5 05 -13/3 06 61/3 25 23/2 26 -61/3'),
        ([(p,m,m)], '01 -5/4 02 7/2 03 -1 23 -7/2 34 13/4 35 -1')]
        trace=[1,-3,2]
    for components,coeff in rows:
        chunks=coeff.split()
        for key,scalar in zip(chunks[::2],chunks[1::2]):
            yield components,tuple(map(int,key)),Q(scalar)
    for distance,scalar in enumerate(trace,1):
        if scalar:yield None,(0,distance),Q(scalar)

def graph(k,components,marks,offset):
    leaf=iter(list(range(40,40+k-2))+[38,39])
    # Leaves 38 and 39 are the y slots. Other leaves are x slots.
    remap={i:38+j for j,i in enumerate(marks)}
    ids=iter([remap[i] if i in remap else next(leaf) for i in range(k)])
    nodes=iter(range(offset,offset+k))
    edges=[]
    def branch(t):
        if t=='*':return next(ids)
        v=next(nodes)
        for u in t:edges.append((v,branch(u)))
        return v
    if components is None:
        for j in range(k):
            edges.extend([(offset+j,offset+(j+1)%k),(offset+j,next(ids))])
    elif components=='fork':
        assert k==8
        edges.extend([(offset+j,offset+(j+1)%7) for j in range(7)])
        edges.append((offset,offset+7))
        edges.extend([(offset+7,next(ids)),(offset+7,next(ids))])
        for j in range(1,7):edges.append((offset+j,next(ids)))
    else:
        for t in components:
            if len(t)==2:edges.append(tuple(map(branch,t)))
            else:branch(t)
    cost=len({j for e in edges for j in e if j<38})
    return edges,cost

def check(k,more=False):
    if k>=7:calibrate(14)
    if k>=8:calibrate(16)
    terms0=list(terms(k,more))
    graphs=[[graph(k,t,y,off) for t,y,c in terms0] for off in [0,10]]
    perms=[p+q for p in permutations([38,39]) for q in permutations(range(40,40+k-2))]
    total=Q(0)
    for j,(r,b) in enumerate(graphs[1]):
        sums=[0]*(j+1)
        for p in perms:
            rp=[tuple(p[v-38] if v>=38 else v for v in e) for e in r]
            for i in range(j+1):
                sums[i]+=close(graphs[0][i][0]+rp)
        for i,w in enumerate(sums):
            a=graphs[0][i][1]
            assert a+b<=2*k and (a+b)%2==0
            total+=Q(w*(1 if i==j else 2),len(perms)*3**((a+b)//2))*terms0[i][2]*terms0[j][2]
    print('degree',k,'squared norm',total,'cost at most',2*k,flush=True)
    assert total==0

# At a stationary x, a tree containing both y slots evaluates to r^j a^(cost-j).
# The j cubics on the path between the two y slots each act by r.
def specialized(k,more=False):
    out=Counter()
    for t,y,c in terms(k,more):
        if t is None or t=='fork': continue
        edges,cost=graph(k,t,y,0)
        path=[(38,None,0)]
        for u,parent,d in path:
            if u==39:
                out[(len(t)-1,cost-d+1,d-1)]+=c
                break
            for a,b in edges:
                if a==u and b!=parent:path.append((b,u,d+1))
                if b==u and a!=parent:path.append((a,u,d+1))
    return {e:s for e,s in out.items() if s}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    for k in map(int,sys.argv[1:] or [6,7]):
        check(k)
        print('forest coefficients (powers of n,a,r)',specialized(k))
