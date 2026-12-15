# SPDX-License-Identifier: Apache-2.0
"""Independent prime search by reduced forms. No input tables of primes."""
from math import isqrt, comb, prod
from fractions import Fraction as Q

def denominators():
    B=[Q(1)]
    for k in range(1,13):
        B.append(-sum(comb(k+1,j)*B[j] for j in range(k))/(k+1))
    return [(B[2*j]/(4*j)).denominator for j in range(1,7)]


def h(D):
    # Count every reduced form of discriminant -D, including imprimitive forms.
    count=0
    for a in range(1,1+isqrt(D//3)):
        for b in range(-a+1,a+1):
            c,r=divmod(b*b+D,4*a)
            if r==0 and (a<c or a==c and b>=0):
                count+=1
    return count

def valuation(n,p):
    k=0
    while not n%p:
        n//=p
        k+=1
    return k

def minkowski(p):
    n=12//(p-1)
    t=0
    while n:
        t+=n
        n//=p
    return t

def split(p):
    if p<5:return True
    total=p//12+int(p%4==3)+int(p%3==2)
    return h(4*p)==2*total

def search():
    product=1
    d=1
    for p in range(2,4096):
        if any(p%d==0 for d in range(2,isqrt(p)+1)) or not split(p):continue
        m=minkowski(p)
        t=24//(p-1) if 12%(p-1)==0 else 1
        print(p,m,t,m+t)
        product*=p**(m+t)
        d*=p**m
    print("Eisenstein denominators",denominators())
    assert prod(denominators())==d
    return product

if __name__=='__main__':
    print("p Minkowski extra total")
    answer=search()
    print(answer)
    # Independent comparisons after computing the integer.
    assert answer==808017424794512875886459904961710757005754368000000000
    atlas={2:4157776806543360000,3:1345036492800,5:3024000,7:17640,13:156}
    for p,n in atlas.items():
        assert valuation(2*n,p)==minkowski(p)
