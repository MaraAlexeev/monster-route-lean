# SPDX-License-Identifier: Apache-2.0
"""Gram ranks for Sym^a P times Sym^b P. Python 3.8+."""
from next_moments import *
from molien import prod,power
from itertools import combinations
prime=1000003
def eliminate(G):
    pivots={}
    for k,row in enumerate(G):
        v=[t%prime for t in row]
        assert v==[G[i][k]%prime for i in range(len(G))]
        for i in range(len(v)):
            if v[i]:
                if i in pivots:
                    v=[(x-v[i]*y)%prime for x,y in zip(v,pivots[i])]
                else:
                    inv=pow(v[i],-1,prime)
                    pivots[i]=[(x*inv)%prime for x in v]
                    break
    return len(pivots)

def blocks(k):
    # The first a slots are red, the rest blue. For a fixed complete matching
    # p:right->left, color a subset on the right and use its image on the left.
    # Summing over all colorings permits using the same double cosets for every a.
    masks=[tuple(c for j in range(i+1) for c in combinations(range(k),j)) for i in [k//2]][0]
    ranks=Counter()
    reps={}
    graphs=sorted(diagrams(k),key=lambda w:-len(symmetries(w)))
    for w in graphs:
        H=symmetries(w)
        rep={}
        for c in masks:
            if c in rep:continue
            for h in H:rep[tuple(sorted(h[i] for i in c))]=ranks[len(c)]
            ranks[len(c)]+=1
        reps[w]=rep
    G={i:[[0]*t for _ in range(t)] for i,t in ranks.items()}
    for j,w in enumerate(graphs):
        for z in graphs[j:]:
            totals=Counter()
            mass=0
            for p,c,v in matchings(w,z):
                mass+=c
                for subset in masks:
                    image=tuple(sorted(p[i] for i in subset))
                    a=len(subset)
                    totals[a,reps[w][image],reps[z][subset]]+=c*v
            assert mass==factorial(k)
            for (a,r,s),val in totals.items():
                G[a][r][s]=val
                if z!=w:G[a][s][r]=val
    for a,T in sorted(G.items()):
        r=eliminate(T)
        dim=mean(prod(sym[a],sym[k-a]))
        print(k,a,k-a,len(T),r,dim,"gap",dim-r)
        assert r<=dim
        if a*2==k:
            rev={}
            for w in graphs:
                for c,index in reps[w].items():
                    if len(c)!=a: continue
                    other=reps[w][tuple(i for i in range(k) if i not in c)]
                    assert rev.setdefault(index,other)==other
            skew=eliminate([[x-y for x,y in zip(row,T[rev[i]])] for i,row in enumerate(T)])
            target=(dim-mean([sym[a][j] for j in power[2]]))//2
            print('skew rank',skew,'target',target)
            assert skew==target


if __name__=="__main__":
    for size in [14,16]:print(size,calibrate(size))
    for k in [int(i) for i in sys.argv[1:]] or [2,3,4,5,6,7,8]:blocks(k)
