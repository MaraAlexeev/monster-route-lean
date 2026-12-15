# SPDX-License-Identifier: Apache-2.0
"""Check every character block of the matrix Hessian at the 24-cycle.
Python 3, standard library. Integer matrices represent twice the time-squared form.
"""
from itertools import combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
n = 24
edges = [tuple(sorted((i, (i+1)%n))) for i in range(n)]
def mask(e):
    return (1 << e[0]) ^ (1 << e[1])
@lru_cache(None)
def jordan(a,b):
    z=Counter()
    for x,y in set([a,a[::-1]]):
        for s,t in set([b,b[::-1]]):
            if y==s:
                z[x,t]+=1
                z[t,x]+=1
    return z
def dot(A,B):
    return sum(v*B[k] for k,v in A.items())
def calc(x,y):
    i,a=x
    j,b=y
    s=2*dot(jordan(i,a),jordan(j,b))-dot(jordan(i,b),jordan(j,a))-dot(jordan(i,j),jordan(a,b))
    if i==j:
        s+=6*((a[0]!=a[1])+1)*(a==b)-sum(dot(jordan(k,a),jordan(k,b)) for k in edges)
    return s
def restrict(M,V):
    return [[sum(q*r*M[i][j] for i,q in a.items() for j,r in b.items()) for b in V] for a in V]
blocks=defaultdict(list)
for i in edges:
    for a in combinations_with_replacement(range(n),2):
        if a not in edges: blocks[mask(i)^mask(a)].append((i,a))
counts=Counter()
for c,L in blocks.items():
    Q=[[calc(i,j) for j in L] for i in L]
    k=len(L)
    if bin(c).count('1')==4:
        assert k in (1,2)
        assert Q==[[4 if i==j else -4 for i in range(k)] for j in range(k)]
        counts['four vertices']+=1
    elif k<=4:
        assert bin(c).count('1')==2
        assert Q==[[2]*k]*k
        counts['nonadjacent']+=1
    else:
        assert k==26
        e=next(i for i in edges if mask(i)==c)
        # Solve the repeated-edge constraints by rational RREF. More
        # equations could only reduce the tested tangent space.
        rows=[]
        for i in edges:
            rows.append([F((j==e)*jordan(i,i)[a]+2*(j==i)*jordan(i,e)[a])*((a[0]!=a[1])+1) for j,a in L])
        pivots=[]
        for col in range(k):
            r=len(pivots)
            t=next((a for a in range(r,len(rows)) if rows[a][col]),None)
            if t is None: continue
            rows[r],rows[t]=rows[t],rows[r]
            rows[r]=[x/rows[r][col] for x in rows[r]]
            for h in range(len(rows)):
                if h!=r and rows[h][col]:
                    rows[h]=[x-rows[h][col]*y for x,y in zip(rows[h],rows[r])]
            pivots.append(col)
        V=[dict([(i,F(1))]+[(p,-rows[t][i]) for t,p in enumerate(pivots)]) for i in range(k) if i not in pivots]
        assert len(V)==2
        (a,b),(d,f)=restrict(Q,V)
        assert a*f==b*d and b==d and a>=0 and f>=0 and a+f>0
        counts['adjacent']+=1
assert sum(map(len,blocks.values()))==24*(300-24)
print('Matrix blocks verified:',dict(counts))
