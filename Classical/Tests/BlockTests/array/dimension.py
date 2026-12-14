"""Exact dimensions using the invertible Vandermonde basis on each tensor index."""
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from math import comb
N=14
rr=[Q(i+1,15)-Q(1,6) for i in range(N)]
a=Q(5,3)
chi=[1]
for r in rr:
    chi=[x-r*y for x,y in zip([0]+chi,chi+[0])]
assert chi[-1]==1 and all(sum(c*r**i for i,c in enumerate(chi))==0 for r in rr)
powers=[(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)]
def row(k,L):
    out={}
    def add(u,v,w,c):
        if u==N:
            for i,b in enumerate(chi[:-1]):add(i,v,w,-c*b)
        else:
            var=tuple(sorted([u,v,w]))
            out[var]=out.get(var,0)+Q(c)
    for v,w,c,j in L:
        add(k+j,v,w,c)
    return {x:c for x,c in out.items() if c}
polys=[[(u,v,1,0)] for u,v in powers]+[
    [(i,5-i,1,0) for i in range(6)]+[(i,4-i,c,j) for i in range(5) for c,j in [(-a,0),(-1,1)]],
    [(4,0,1,0),(3,1,-1,0)],[(4,0,1,0),(2,2,-1,0)],
    [(5,0,1,0),(4,1,-3,0),(3,2,2,0)],
    [(6-i,i,(-1)**i*comb(6,i),0) for i in range(7)]]
P={}
def impose(M):
    M=M.copy()
    while M:
        p=min(M)
        q=M[p]
        if p not in P:
            P[p]={z:c/q for z,c in M.items()}
            return
        for z,c in P[p].items():
            M[z]=M.get(z,0)-q*c
            if M[z]==0:del M[z]
def nfree():return comb(N+2,3)-len(P)
for poly in polys:
    for k in range(N):impose(row(k,poly))
assert nfree()==430
print("154 rows, rank",len(P),"dimension",nfree())
for degree in (0,1):
    for j,k in combinations_with_replacement(range(N),2):
        impose({tuple(sorted([degree,j,k])):Q(1)})
    assert nfree()==[375,330][degree]
    print("fix through degree",degree,"rank",len(P),"dimension",nfree())
assert nfree()==330
