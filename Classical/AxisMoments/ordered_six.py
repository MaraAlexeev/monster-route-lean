# SPDX-License-Identifier: Apache-2.0
"""Compute exact ranks and Gram entries modulo a prime, including 20-vertex
contractions obtained by projecting onto tensors with six open slots."""
from extended import *

def label(g,ids,off=0):
    def at(x):
        return ids[-1-x] if x<0 else x+off
    return [(at(i),at(j)) for i,j in g]

def six_diagrams():
    # Short hexagons and pentagons with one fork supplement all 175 forests.
    words=list(diagrams(6))+['R(xx)xxxx']
    for w in words:
        g,_,_=parse(w)
        H=symmetries(w)
        seen=set()
        for p in permutations(range(6)):
            if p in seen:continue
            for h in H:seen.add(tuple(p[i] for i in h))
            yield label(g,[-1-i for i in p])


def inverse(G):
    # Return a nonsingular principal submatrix and its modular inverse
    piv={}
    for k,x in enumerate(G):
        a=[i%prime for i in x]
        for j,b in piv.items():
            if a[j]:
                a=[(u-a[j]*v)%prime for u,v in zip(a,b)]
        if a[k]:
            a0=pow(a[k],-1,prime)
            piv[k]=[i*a0%prime for i in a]
    idx=list(piv)
    T=[[G[i][j]%prime for j in idx]+[int(i==j) for j in idx] for i in idx]
    for j,a in enumerate(T):
        inv=pow(a[j],-1,prime)
        a[:]=[v*inv%prime for v in a]
        for k,b in enumerate(T):
            if k!=j and b[j]:
                T[k]=[(v-b[j]*w)%prime for v,w in zip(b,a)]
    return idx,[row[len(idx):] for row in T]


def six_basis():
    graphs=list(six_diagrams())
    G=[]
    for i,g in enumerate(graphs):
        left=label(g,range(30,36))
        vals=[close(left+label(h,range(30,36),10))%prime for h in graphs[:i+1]]
        G.append(vals+[0]*(len(graphs)-len(vals)))
        for j in range(i):G[j][i]=vals[j]
    I,M=inverse(G)
    assert len(I)==mean([i**6 for i in chi])==196
    return [graphs[i] for i in I],M

def arm(ns):
    # One trivalent center, three arms carrying four leaves in all.
    # Vertices 0..4. External leaves -1..-4, three ordered ends -5..-7.
    assert len(ns)==3 and sum(ns)==4
    g=[]
    i=0
    for j,n in enumerate(ns):
        last=0
        for k in range(n):
            i+=1
            g.extend([(last,i),(i,-i)])
            last=i
        g.append((last,-5-j))
    return g

def interface(a,b):
    l=label(arm(a),list(range(30,34))+[40,41,42])
    return [l+label(arm(b),list(p)+[43,44,45],5) for p in permutations(range(30,34))]


def projection_vector(a,b,graphs):
    h=interface(a,b)
    return [sum(close(label(g,range(40,46),10)+v) for v in h)%prime for g in graphs]

def dot(v,w):return sum(i*j for i,j in zip(v,w))%prime

def weighted(u,M,v):return dot(u,[dot(r,v) for r in M])
