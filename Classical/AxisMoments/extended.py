# SPDX-License-Identifier: Apache-2.0
"""Extend the invariant space with maps through three ordered slots."""
from two_blocks import *
from itertools import permutations
from molien import p as chi
def ordered(k,n):
    # k leaves, n distinguishable red ones and k-n interchangeable blue.
    masks=list(permutations(range(k),n))
    count=0
    reps={}
    graphs=sorted(diagrams(k),key=lambda w:-len(symmetries(w)))
    for w in graphs:
        H=symmetries(w)
        rep={}
        for c in masks:
            if c in rep:continue
            for h in H:rep[tuple(h[i] for i in c)]=count
            count+=1
        reps[w]=rep
    G=[[0]*count for i in range(count)]
    for j,w in enumerate(graphs):
        for z in graphs[j:]:
            mass=0
            for p,c,v in matchings(w,z):
                mass+=c
                for subset in masks:
                    image=tuple(p[i] for i in subset)
                    r,s=reps[w][image],reps[z][subset]
                    G[r][s]+=c*v
                    if z!=w:G[s][r]+=c*v
            assert mass==factorial(k)
    dim=mean(prod(sym[k-n],[a**n for a in chi]))
    print('ordered',k,n,len(G),eliminate(G),dim,flush=True)
    assert eliminate(G)==dim


def theta(lengths):
    # two degree-three ends, paths whose intermediate vertices carry leaves
    j=2
    g=[]
    for length in lengths:
        nodes=[0]+list(range(j,j+length))+[1]
        g+=list(zip(nodes,nodes[1:]))
        g+=[(w,1-w) for w in nodes[1:-1]]
        j+=length
    assert j==10
    return g

def colored(words):
    masks=list(combinations(range(8),4))
    count=0
    reps={}
    cuts=[]
    for w in words:
        H=symmetries(w)
        rep={}
        for c in masks:
            if c in rep:continue
            for h in H:rep[tuple(sorted(h[i] for i in c))]=count
            cuts.append((w,c))
            count+=1
        reps[w]=rep
    return masks,reps,cuts
