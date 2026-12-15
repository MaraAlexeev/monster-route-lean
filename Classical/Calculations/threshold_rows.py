# SPDX-License-Identifier: Apache-2.0
"""Exact certificates for ThresholdRows.md. Run with ordinary Python and assertions."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from functools import lru_cache
def moments(n):
    u=8*n+4
    l=6*(n-3)*(n+4)
    orig=[1938,0,780*l,-132*l*u,468*l*l+132*l*u*u,-45*l*u**3-160*u*l*l]
    return [Q(sum(comb(i,j)*(3*n-2)**(i-j)*(orig[j]-u**j) for j in range(i+1)),7**i) for i in range(6)]
def valid(n):
    return [a for a in range(2-n,n+1,2) if a not in [0,-1] and 7*a>=-5*n-6]
@lru_cache(maxsize=100000)
def label(j,a):
    if a==j+1:return (1,1)
    r,s=(j-a,j-a) if a>0 else (-a,-a-1)
    assert 1<=r<j and 1<=s<=j and abs((j+1)*r-j*s)==abs(a-j)
    return (r,s)
def passes(j,a,b,c):
    if a+b+c==j-1:return True
    x,y=label(j,a)
    u,v=label(j,b)
    t,w=label(j,c)
    if (x+u+t)%2!=1 or (y+v+w)%2!=1:
        x,y=j-x,j+1-y
    return ((x+u+t)%2 and (y+v+w)%2 and abs(u-t)<x<min(u+t,2*j-u-t)
            and abs(v-w)<y<min(v+w,2*(j+1)-v-w))
def row(n,a):
    U=8*n+4
    W=7*a-3*n+2
    Z=54*(n-3)*(n+4)
    z2=Q(W*W,Z)
    p=1+Q(W*(U-W),Z)
    D=4+15*Q(U*U,Z)
    h=(18*z2+3*Q(U*W,Z)+Q(8,5))/D
    g=Q(7,5);mu=Q(3,7)
    L=2/mu**2-2*p*p
    J=2*h*(2-h)/mu-2*h*h-2*z2*(g-h)**2
    K=-2*(g-h)*W*(1/mu+p)*D
    J*=Z*D**2
    off=84*(1-n)
    return L,(K-off*L)/126,(J-2*off*K+off**2*L)/126**2
def allowed(n,a,S):
    A=sorted({b+c for b,c in combinations(S,2) if passes(n-1,a,b,c) and passes(n+1,a,b,c)})
    l,k,j=row(n,a)
    if l<0:return False
    if l==0:return k==j==0
    if not A:return False
    r,s=A[0],A[-1]
    if not r*l<=k<=s*l or j-(r+s)*k+r*s*l>0:return False
    if any(j-(u+v)*k+u*v*l<0 for u,v in zip(A,A[1:])):return False
    return k*k<=l*j
def survivors(n):
    S=valid(n)
    while True:
        T=[a for a in S if allowed(n,a,S)]
        if S==T:return T
        S=T

from itertools import combinations_with_replacement
def rhs(n,a):
    U=8*n+4; W=7*a-3*n+2; Z=54*(n-3)*(n+4)
    z2=Q(W*W,Z)
    D=4+15*Q(U*U,Z)
    h=(18*z2+3*Q(U*W,Z)+Q(8,5))/D
    g=Q(7,5);mu=Q(3,7);charge=Q(196,5)/D
    R=Q(260,3)-2*z2
    M=-Q(44*W,3)-(W+U)*z2
    H=(5*h+2*charge)/mu-h-z2*(g+h)
    A=(M+(3*n-2)*R)/7
    H2=(Z*(D*H-Q(8,5)*R)-3*U*M)/18
    B=(H2+2*(3*n-2)*M+(3*n-2)**2*R)/49
    return (R,2*A,2*B)+tuple(y*Z/49 for y in row(n,a))
def system(n):
    S=survivors(n)
    T=[abc for abc in combinations_with_replacement(S,3) if all(passes(j,*abc) for j in (n-1,n+1))]
    m=len(S); d=len(T)
    M=[[0]*(d+m) for _ in range(6*m+6)]
    D=[0]*(6*m)+moments(n)
    for i,a in enumerate(S):
        for j,z in enumerate(rhs(n,a)):
            M[6*i+j][d+i]=-z
            M[6*m+j][d+i]=a**j
        for k,tr in enumerate(T):
            if a not in tr:continue
            bc=list(tr);bc.remove(a)
            b,c=bc
            for j,x in enumerate([1,b+c,b*b+c*c]+[(b-c)**2*(b+c)**u for u in range(3)]):
                M[6*i+j][k]=x*(1+(b!=c))
    return M,D,T,S


def solve(rows,full=False):
    """Particular rational solution of augmented rows, free entries zero."""
    piv={}
    for r in rows:
        row=list(map(Q,r))
        for j in sorted(piv):
            if row[j]:
                row=[v-row[j]*w for v,w in zip(row,piv[j])]
        if any(row):
            i=next(k for k,v in enumerate(row) if v)
            assert i<len(row)-1
            piv[i]=[v/row[i] for v in row]
    if full: assert len(piv)==len(row)-1
    ans=[Q(0)]*(len(row)-1)
    for i in sorted(piv,reverse=True):
        ans[i]=piv[i][-1]-sum(x*y for x,y in zip(piv[i],ans))
    assert all(sum(x*y for x,y in zip(r,ans))==r[-1] for r in rows)
    return ans

def impossible(n,zero):
    A,d,T,S=system(n)
    cols=list(zip(*A))
    y=solve([list(cols[i])+[0] for i in sorted(zero)]+[d+[-1]])
    c=[sum(v*w for v,w in zip(y,col)) for col in cols]
    assert all(x>=0 for x in c)
    assert sum(v*w for v,w in zip(y,d))==-1
    print('index',n,'labels',S,'triples',len(T),'positive coefficients',sum(x>0 for x in c))
    print('dual',[(T[i] if i<len(T) else S[i-len(T)],str(v)) for i,v in enumerate(c) if v])

def possible():
    A,d,T,S=system(13)
    B=[(-5,-5,11),(-5,5,5),(-5,5,11),(-5,7,7),(1,1,11),(1,5,7),(5,5,5),
       (5,5,11),(5,7,7),(7,7,11),(11,11,11),-5,1,5,7,11]
    J=[(T+S).index(x) for x in B]
    v=solve([[r[i] for i in J]+[rhs0] for r,rhs0 in zip(A,d)],full=True)
    assert all(x>0 for x in v)
    assert v[-5:]==[51,238,918,595,135]
    C=[84,85,87,89,92,14,22,11,4,20,55,2,29,7,6,15,57,1,9,18,21,41,13,33,56,8,16,5,82,35,42,12,66,38,34]
    targets=[1,1,1,1,1,174828,741424,274210,1,697817,1,1,1,82799,1,115050,1,1,1063415,536227,525037,14152,175241,85264,1,835120,310878,1,1,142855,528460,310721,1,133492,243968]
    cols=list(zip(*A))
    dual=solve([list(cols[i])+[0] for i in J]+[list(cols[i])+[t] for i,t in zip(C,targets)])
    coeff=[sum(v*w for v,w in zip(dual,col)) for col in cols]
    assert all(x==0 if i in J else x>0 for i,x in enumerate(coeff))
    assert sum(v*w for v,w in zip(dual,d))==0
    print('index 13 unique. All',len(cols)-len(J),'other columns eliminated, minimum coefficient',min(t for t in coeff if t))
    print('index 13 formal solution',[(b,str(x)) for b,x in zip(B,v)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use assertions.')
    impossible(11,[46,49,37,22,6,34,51,33,41,28,42,5,20,13,9,40,3,47,30,19,39,45,35,38,10,24,26,52,36,50,0,16,48,53,29,44,4,12])
    impossible(12,[66,50,20,67,63,69,71,47,18,64,70,42,6,0,45,49,58,68,44,26,62,12,56,27,37,39,32,38,41,55,23,65,53,52,46,54,35,51,34,40,59,7,3,48])
    possible()
