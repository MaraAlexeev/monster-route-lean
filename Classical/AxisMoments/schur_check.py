# SPDX-License-Identifier: Apache-2.0
"""Exact multiplicity and coefficient checks for SchurCheck.md. No GAP program run."""
from fractions import Fraction as Q
from independent_hexagon import (P as p, R as r, sizes, N, D, n, b, spectrum,
                                 compatible_labels)
from local_support import (F, A, U, L, P, average, row_of_degree, powers, symmetric,
                           hcounts, fusion, hcenter)


Y=251098487132187500
small=842609326
constituents=[1,D,small,F,36173193327999,A,Y,U,L]


def weight(v):
    return sum(Q(m,N)*a for a,m in zip(v,sizes))


def inner(v,w):
    return weight([x*y for x,y in zip(v,w)])


def residual(v,orthogonal):
    for w in orthogonal:
        q=inner(v,w)/inner(w,w)
        v=[x-q*y for x,y in zip(v,w)]
    return v


def verify_characters():
    syms=[symmetric(k) for k in range(5)]
    chi={d:row_of_degree(d) for d in constituents}
    assert sum(constituents)==N
    assert all(average(chi[d],chi[e])==int(d==e)
               for d in constituents for e in constituents)
    for d in constituents:
        x=chi[d]
        assert sum(c*x[j] for c,j in zip(hcounts,fusion))==hcenter[0]
        assert average([x[i] for i in powers[2]])==1
        mult=[average(x,v) for v in syms]
        print('Irrep',d,'symmetric multiplicities',*mult)
        if d in (Y,U,L):
            assert mult==[0,0,0,0,{Y:2,U:1,L:0}[d]]
    assert average(chi[U],P,P,P,P)==1
    assert average(chi[U],chi[F],P,P)==1
    assert average(chi[F],P,P)==1
    # Identify which symmetric constituent receives -7/3 in K.
    C=Q(13858,3)
    assert 1+D+F+small==D*(D+1)//2
    assert C+899*D+Q(155,3)*small-Q(7,3)*F==C*D/2


def verify_pairing():
    assert list(compatible_labels())==[p]
    assert weight(r)==Q(16,3)+1024*n*Q(4371,D)
    for i,(x,y) in enumerate(zip(p,r)):
        if x!=4:
            continue
        other=list(r)
        other[i]=36-y  # interchange 4 and 32
        assert weight(other)!=weight(r)
    other=list(r)
    a,c=[j for j,x in enumerate(p) if x==4]
    other[a],other[c]=other[c],other[a]
    assert weight(other)!=weight(r)
    # Check F_x^2 in terms of the sign, F_x, identity, and x tensor x.
    for u in spectrum:
        sign=-1 if u==Q(1,48) else 1
        assert u*u==Q(7,512)*sign+Q(5,12)*u+Q(25,4608)+Q(35,3)*n*(u==b)
    lower=[]
    for j,k in ((0,0),(1,0),(2,0),(0,1),(3,0),(1,1)):
        v=residual([x**j*y**k for x,y in zip(p,r)],lower)
        assert inner(v,v)>0
        lower.append(v)
    R=residual([x**4 for x in p],lower)
    S=residual([Q(7,27)*(x**4+x*x*y) for x,y in zip(p,r)],lower)
    # Also evaluate the actual, unprojected kernels. Remove terms of degree <=3.
    positions=[Q(x,1024)-Q(1,192) for x in p]
    assert R==residual([(1024*z)**4 for z in positions],lower)
    kernel=[]
    for y,z in zip(r,positions):
        cross=Q(7,512)*(Q(y,1024)-Q(1,192))+Q(5,12)*b*z+Q(25,4608)*n+Q(35,3)*z*z
        kernel.append(1024**4*z*z*(cross+Q(7,3)*z*z)/54)
    assert S==residual(kernel,lower)
    assert S[0]>0
    sigma=inner(R,S)/S[0]
    theta=(R[0]-Y*sigma)/U
    z=S[0]/(Y*sigma)
    assert inner(R,R)==Y*sigma*sigma+U*theta*theta
    assert inner(S,S)==Y*(z*sigma)**2
    assert (sigma,theta,z)==(Q(19456,1869638145375),Q(1024,47638379944155),Q(176,513))
    s,t=sigma/1024**4,theta/1024**4
    assert s>t>0 and z>0
    print('Centered s, t and pair compression',s,t,z)
    print('Rank of Schur residual',Y+U,'rank through four',N-L)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify_characters()
    verify_pairing()
