# SPDX-License-Identifier: Apache-2.0
"""Charge exclusion under primary table identities. Use python3 -B gap.py."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'AxisMoments'))
from fractions import Fraction as F
from itertools import permutations
from math import comb
import mixed_maximum as mm

def dist2(lo,hi):
    if lo<=0<=hi:return 0
    return min(lo*lo,hi*hi)
def test(I,depth=0):
    cost=0
    for i,(l,r) in enumerate(I):
        y,z=I[(i+1)%3],I[(i+2)%3]
        u,v=y[0]+z[0],y[1]+z[1]
        # x [(x-1)^2 (x-8)^2 + (17-x-(y+z-5)^2)^2]
        cost+=l*(dist2(l-1,r-1)*dist2(l-8,r-8)+
                 dist2(17-r-max((u-5)**2,(v-5)**2),17-l-dist2(u-5,v-5)))
    if cost>=18:return 1
    assert depth<50,(I,cost)
    i=max(range(3),key=lambda j:I[j][1]-I[j][0])
    l,r=I[i]
    m=(l+r)/2
    return sum(test(I[:i]+[k]+I[i+1:],depth+1) for k in [(l,m),(m,r)])
if __name__=='__main__':
    A=[F(0),F(2,5)]; B=[F(2,5),F(3)]; C=[F(3),F(9)]
    print("box count",sum(test(I) for I in [[A,A,B],[A,B,C],[B,C,C],[B,B,B]]))

def spectral(c):
    c=F(c)
    a,n,t=2-c/6,c*(24-c)/48,c/12
    primary=[196883,0,F(13858,3)*n,899*a*n,
             F(644,3)*a*a*n+F(2050,9)*n*n,
             F(175,3)*a**3*n+F(1075,9)*a*n*n]
    J=[16**j*(sum(comb(j,k)*t**(j-k)*primary[k] for k in range(j+1))-(a+t)**j)
       for j in range(6)]
    return a,n,t,J

R=mm.mul([0,1],[-1,1],[-1,1],[-8,1],[-8,1])
H=mm.mul([0,1],[-8,1],[-8,1],[12,-5])
points=tuple(F(i) for i in range(8))
basis=[mm.lagrange(points,v) for v in points]
def interpolate(values):
    return [sum(b[j]*v for b,v in zip(basis,values)) for j in range(8)]

# Q(x,y,z) = sum_cyc x ((x-1)^2(x-8)^2 + (17-x-(y+z-5)^2)^2)
# Collect distinct permutations. Input powers are descending.
def total(c):
    mm.b,mm.n,t,J=spectral(c)
    n=mm.n
    coeff=[0,128,-320,696,-128,96,-116,4,6,98,-20,8,0,-18,1,1]
    powers=[(i,j,k) for i in range(6) for j in range(i+1) for k in range(j+1)
            if i+j+k<=5]
    def verify(x,y,z):
        return sum(q*( (q-1)**2*(q-8)**2+(17-q-(x+y+z-q-5)**2)**2 ) for q in (x,y,z))
    def row(x):
        r=mm.rhs(x/16-t)
        def pair(p,q):
            return r[mm.powers.index(tuple(sorted((p,q),reverse=True)))]
        def cond(j,k):
            return 16**(j+k)*sum(comb(j,p)*comb(k,q)*t**(j+k-p-q)*pair(p,q)
                                 for p in range(j+1) for q in range(k+1))
        return n*sum(s*x**i*len(set(permutations((i,j,k))))*cond(j,k)
                    for s,(i,j,k) in zip(coeff,powers))
    if c==F(1,2):
        # Polynomial identity by interpolation on a grid
        for x in range(6):
            for y in range(x+1):
                for z in range(y+1):
                    assert verify(x,y,z)==sum(s*sum(x**i*y**j*z**k for i,j,k in set(permutations(w))) for s,w in zip(coeff,powers))
    p=interpolate(list(map(row,points)))
    for i in [7,6]:
        for j in range(5):p[j+i-5]-=p[i]*R[j]
    return n,mm.dot(R,J),mm.dot(H,J)/343,mm.dot(p,J),p[6],p[7]

def controls():
    values=[total(F(1,2)+s/10**6) for s in points]
    for v,l,u in zip(zip(*values),
            [F(6,25),0,96255,None,None,None],
            [F(1,4),44,96257,1650000*F(61,250),0,0]):
        coeff=interpolate(v)
        inf=coeff[0]+sum(min(0,t) for t in coeff[1:])
        sup=coeff[0]+sum(max(0,t) for t in coeff[1:])
        print("range",float(inf),float(sup))
        if l is not None: assert inf>=l
        if u is not None: assert sup<=u
        if v==tuple(z[0] for z in values): assert inf>F(61,250)
if __name__=='__main__': controls()

def constants():
    # Change to the approximate-sign argument, in its normalization.
    A=F(13858,3); N=196883; M0=40; d=F(1,150)
    beta=899/A; B=155/(3*A)
    w=F(1,7); a=F(1,10); p=F(84,1000)
    assert F(2*1650000,18)/A<M0
    assert M0<F(13,2)**2 and F(13,2)/d==975<32**2
    assert 2*d*32/3<w and 2*d*F(13,2)+d*d<a
    assert A*A*p*p>(F(644,3)*16+F(2050,9))*M0
    r=16; c=F(9,5); t=F(4,5)
    U,V=1+3*(beta-B),2*(beta-3*B)-3*(beta-B)*w*w
    l=1+2*r/A+a/6
    k,P,Q=3*(2*t-l*t*t),4*(3*t-l*t*t),8*t*t
    D=p*(P*(beta-B)+Q*(beta**2-B**2))
    E=V-(P*(1-B)+Q*(1-B*B))*M0/N-D/(2*c)
    W=U+P*B+Q*B*B+c*D/2
    assert E>0 and k>0 and 4*k*E-W*W>F(7,100)
    print('Sign certificate margin',float(4*k*E-W*W))
    assert H == [0,768,-512,92,-5]
    assert mm.mul([-1,1],[-1,1],[-343,82,-5])==[-343]+H[1:]
    assert 343*F(2,5)*(8-3)**2>=343
    assert 343*(1-F(2,5))**2>45
    assert 96256+45+975<97328 and 96256-45-975>0
    assert F(44*96301,10)<652**2
    lower=2*((96256-45)*(F(1,16)-F(500001,12000000))-F(652,16))
    assert lower>3920
    assert A<68**2 and (3920-32*68)**2*564>F(42,100)**2*96256**2
    assert (1-F(500001,24000000))*F(42,100)>F(2,5)>F(9,23)
    print('Charge gap arithmetic verified.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    constants()
