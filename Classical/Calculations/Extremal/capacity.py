# SPDX-License-Identifier: Apache-2.0
"""Exact audit of Virasoro Gram blocks, no external packages."""
from fractions import Fraction as F
from functools import lru_cache

def parts(n, minpart, maxpart=6):
    if n == 0:
        yield ()
    for a in range(min(n,maxpart),minpart-1,-1):
        for rest in parts(n-a,minpart,a):
            yield (a,)+rest

@lru_cache(None)
def inner(h,word):
    """Expectation in norm-one highest state of weight h, factors L(word[k])."""
    if not word: return F(1)
    if sum(word) or word[0]<0 or word[-1]>0: return F(0)
    if not word[0]: return h*inner(h,word[1:])
    k=next(j for j,x in enumerate(word) if x<=0)
    a,b=word[k-1:k+1]
    pre,post=word[:k-1],word[k+1:]
    return (inner(h,pre+(b,a)+post)
        +(a-b)*inner(h,pre+(a+b,)+post)
        +(2*(a**3-a) if a+b==0 else 0)*inner(h,pre+post))

def solve(G,v):
    M=[row+[x] for row,x in zip(G,v)]
    for j,row in enumerate(M):
        assert row[j] > 0
        row[:]=[x/row[j] for x in row]
        for i,other in enumerate(M):
            if i!=j: other[:]=[x-other[j]*y for x,y in zip(other,row)]
    return [row[-1] for row in M]

def block(h,n):
    basis=list(parts(n-h,1 if h else 2))
    G=[[inner(h,p[::-1]+tuple(-x for x in q)) for q in basis] for p in basis]
    def pairing(p):
        k,v=n,1
        for a in p: k,v=k-a,v*(k+a-2)
        assert k==h
        return v
    b=list(map(pairing,basis))
    x=solve(G,b)
    norm=sum(a*c for a,c in zip(x,b))
    print(h,n,basis, 'b =', b, 'x =',list(map(str,x)),'norm =',norm)
    print('G =', [[int(a) for a in row] for row in G])
    return norm,dict(zip(basis,x))

def audit():
    c = {(n,h):block(h,n)[0] for n in (2,3,4,5,6)
         for h in range(n%2,n+1,2) if h != 1}
    d, a, b = 196883, F(13858,3), 899
    assert c[4,0]-F(1,3)==F(5,213)
    assert c[4,2]-1==F(8,41)
    for h,answer in [(0,F(4,d)),(2,4/a),(4,F(2,27)),(6,1)]:
        assert c[6,h]-3*c.get((4,h),0)+2*c.get((2,h),0)==answer
    assert c[5,3]-2==F(1,141)
    assert a==F(5*d,213)-F(7,3) and b==8*a/41-F(7,3)
    assert a+F(2,3)==4620 and b+1==900
    m=d*(d-1)//2
    for size,t1,t2,shift,cap,rank in [
        (m,-d*a/2,d*a*(a-b)/2,F(1,3),282,21296876),
        (m-1,d*a/2-a-d*b,d*a*(a+b)/2-a*a-d*b*b,F(7,3),54,842609326)]:
        assert t1+shift*size==cap*rank
        assert t2+2*shift*t1+size*shift**2==cap**2*rank
    # On each invariant block check the quadratic for the ordered trace.
    for sign,k,M,J in [(-1,-F(1,3),0,0),(-1,F(845,3),0,0),
                       (1,-F(7,3),0,0),(1,F(155,3),0,0),
                       (1,a,0,d),(1,b,a,0)]:
        assert k*k==(F(496,3)-116*sign)*k+F(965,9)*(1+J)+F(40,3)*sign+F(496,3)*M
    assert F(496,3)+F(2,3)==166
    assert F(965,9)+F(1,9)==52+F(166,3)
    assert F(40,3)==52-F(116,3)
    print("Both isometries, all endpoint ranks and the ordered trace constants pass.")

if __name__=='__main__':
    assert __debug__
    audit()
