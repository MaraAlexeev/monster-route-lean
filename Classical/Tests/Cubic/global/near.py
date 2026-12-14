# SPDX-License-Identifier: Apache-2.0
"""Exact interval check. All computations are rational."""
from plane_exact import *
from math import comb
from pathlib import Path
eps=Q(1,10**7)
A=Q(13858,3)
L=[mm.lagrange(r,u) for u in r]
eta=[[Q(int(v),10**12) for v in line.split()] for line in Path(__file__).with_name('dual.txt').read_text().splitlines()]

def coefs(values,points):
    return [sum(v*p[j] for v,p in zip(values,points)) for j in range(len(values))]
def shift(p,x):
    return [sum(p[j]*comb(j,i)*x**(j-i) for j in range(i,len(p))) for i in range(len(p))]
def delta(p,x):
    return sum(abs(t)*eps**i for i,t in enumerate(shift(p,x)) if i)

def counts():
    # The first five moments and the dimension recover the reference counts.
    for p in L:
        assert sum(d)*max(delta(p,x) for x in r)<1
    print('Rounded multiplicities',d)

def row_err():
    # A polynomial interpolant removes the entire degree-five part.
    # The factor times the change in tr X^6 is a scalar sum over all slices.
    R=mm.mul(*[[-u,Q(1)] for u in r])
    center=sum(q*eta[i][6]*r[i]/n for i,q in enumerate(d))
    F=[mm.dot(eta[i],target(x)) for i,x in enumerate(r)]
    P=coefs(F,L)
    value=mm.dot(d,F)
    ref6=list(map(lambda i:eta[i][6],range(6)))
    V=coefs(ref6,L)
    assert V[-1]>0
    points=list(map(Q,range(9)))
    polys=[mm.lagrange(points,u) for u in points]
    error=extra=sq=res=Q(0)
    for i,(x,q) in enumerate(zip(r,d)):
        def f(y):
            return mm.dot([c+(y-x)*m for c,m in zip(eta[i],eta[i+6])],target(y))
        poly=coefs([f(u) for u in points],polys)
        out=[z-y+center*t for z,y,t in zip(poly,P+[0]*3,R+[0]*2)]
        error+=q*delta(out,x)
        sq+=q*delta([V[0]-eta[i][6]+x*eta[i+6][6],V[1]-eta[i+6][6],*V[2:]],x)**2
        extra+=q*delta([0,(eta[i][6]-x*eta[i+6][6])/n,eta[i+6][6]/n],x)
        res+=q*delta(R,x)
    print('Center and losses',*[float(z) for z in [value,error,extra*res,A*sq/(4*V[-1])]])
    assert value>Q(527999,1000) and error+extra*res<Q(121,100) and A*sq/(4*V[-1])<Q(1,1000)
    return value-error-extra*res-A*sq/(4*V[-1])

def create():
    # Expand each of the nine tests as a polynomial in three slots.
    tests=[{(0,p,q):1} for p,q in mm.powers]
    h={(0,j,5-j):2 for j in range(6)}
    for j in range(5):
        h[0,j,4-j]=-2*a
        h[1,j,4-j]=-2
    tests.extend([h,{(0,4,0):1,(0,2,2):-1},{(0,5,0):1,(0,4,1):-3,(0,3,2):2}])
    return tests
def build(i):
    # Row terms, affine weights, and expansion about the three centers.
    P={}
    for c,s,t in zip(eta[i],eta[i+6],create()):
        for (j,k,l),v in t.items():
            for u,w in enumerate([c-r[i]*s,s]):
                p=(j+u,k,l)
                P[p]=P.get(p,0)+w*v
    return P
def bound_triples():
    from itertools import product
    P=[build(i) for i in range(6)]
    losses=[Q(0)]*6
    for t in cwr(range(6),3):
        z={}
        for p in permutations(range(3)):
            for a,w in P[t[p[0]]].items():
                b=tuple(a[p.index(i)] for i in range(3))
                z[b]=z.get(b,0)+w/6
        b={}
        for a,w in z.items():
            for v in product(*(range(i+1) for i in a)):
                u=w
                for j,l,h in zip(t,a,v):u*=comb(l,h)*r[j]**(l-h)
                b[v]=b.get(v,0)+u
        b[0,0,0]-=Q(t==(5,5,5))
        rest=sum(abs(w)*eps**sum(v) for v,w in b.items() if sum(v)>1)
        slopes=[abs(b[tuple(int(i==k) for i in range(3))])*eps for k in range(3)]
        if b[0,0,0]+rest+sum(slopes)<=0:continue
        for i,s in zip(t,slopes):
            losses[i]=max(losses[i],s+(rest+max(0,b[0,0,0]))/3)
    print('Slot losses',*[float(y) for y in losses])
    print('Total triple loss',float(3*A*mm.dot(d,losses)))
    assert 3*A*mm.dot(d,losses)<Q(39678,100)
    return 3*A*mm.dot(d,losses)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    counts()
    lower=row_err()-bound_triples()
    upper=Q(90,11)*eps*9*d[-1]**2
    print('W555 bounds',float(lower),float(upper))
    assert lower>130 and upper<Q(58,1000)
