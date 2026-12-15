# SPDX-License-Identifier: Apache-2.0
"""Elementary checks of the elliptic labels and Ogg primes through 119.
No Monster package required. Characteristic two contributes j=0 separately.
"""
from itertools import product
from math import comb

F=list(product(range(3),repeat=2))
zero,one,I=(0,0),(1,0),(0,1)
def plus(a,b):
    return tuple((x+y)%3 for x,y in zip(a,b))
def times(a,b):
    return ((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)
def minus(a,b):
    return plus(a,times((2,0),b))
def ratio(a,b):
    assert b!=zero
    return next(c for c in F if times(c,b)==a)

def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P
    r,s=Q
    if x==r and plus(y,s)==zero:return None
    slope=ratio(I,plus(y,y)) if P==Q else ratio(minus(s,y),minus(r,x))
    X=minus(times(slope,slope),plus(x,r))
    return (X,minus(times(slope,minus(x,X)),y))

def labels():
    pts={(x,y) for x in F for y in F
         if times(y,y)==plus(plus(times(times(x,x),x),times(I,x)),one)}
    pts.add(None)
    assert len(pts)==13
    P=(zero,one)
    multiples=[None]
    for _ in range(12):
        multiples.append(add(multiples[-1],P))
    assert set(multiples)==pts and add(multiples[-1],P) is None
    D=[k for k,R in enumerate(multiples) if R is None or R[1]==one]
    assert D==[0,1,3,9] and multiples[3]==((1,1),one)
    assert sorted((i-j)%13 for i in D for j in D if i!=j)==list(range(1,13))
    print('E has 13 points. Horizontal y=1 plus O gives',D)
    # Opposite horizontal and the second translated board
    assert [k for k,R in enumerate(multiples) if R is not None and R[1]==(2,0)]==[4,10,12]

def mulpoly(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r

def legendre(p):
    # H(X) divides N(X)^p D(X) - N(X) D(X)^p. Arrays in increasing order.
    n=(p-1)//2
    H=[comb(n,k)**2 % p for k in range(n+1)]
    f=[1,-1,1]
    N=[256*v for v in mulpoly(f,mulpoly(f,f))]
    D=[0,0,1,-2,1]
    r=[0]*(6*p+5)
    for i,a in enumerate(N):
        for j,b in enumerate(D):
            r[p*i+j]+=a*b
            r[i+p*j]-=a*b
    for i in range(len(r)-1,n-1,-1):
        c=r[i]%p
        if c:
            for k,y in enumerate(H):
                r[i-n+k]-=c*y
    return all(x%p==0 for x in r[:n])

def count(p):
    result=[]
    for j in range(p):
        t=j*pow(1728-j,p-2,p)%p
        a,b=(0,1) if j==0 else (1,0) if j==1728%p else (3*t,2*t)
        n=1+sum((y*y-x*x*x-a*x-b)%p==0 for x in range(p) for y in range(p))
        if n==p+1:result.append(j)
    return result

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    labels()
    primes=[p for p in range(3,120) if all(p%q for q in range(2,p))]
    good=[2]+[p for p in primes if legendre(p)]
    print('Rational supersingular j values in every class, p <= 119:',good)
    assert good==[2,3,5,7,11,13,17,19,23,29,31,41,47,59,71]
    assert count(13)==[5]
    assert count(59)==[0,15,17,28,47,48]
    print('Supersingular j values at p=13 and 59:',count(13),count(59))
