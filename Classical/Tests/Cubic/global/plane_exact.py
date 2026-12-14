# SPDX-License-Identifier: Apache-2.0
"""Rational certificate for the six plane energies."""
from mixed_trace import Q, specialized, permutations
from itertools import combinations_with_replacement as cwr
import mixed_maximum as mm
N=196883
a,n=Q(5,3),Q(11,12)
d=(11142,149688,10692,21384,3888,88)
r=tuple(Q(i,9)-Q(1,6) for i in (0,1,3,4,7,9))
assert sum(r)==a
T6=a**6+sum(k*x**6 for k,x in zip(d,r))
def H(k,u,v):
 return sum(u**j*v**(k-j) for j in range(k+1))
def woods(n,a,r):
 p=a*r+2*r*r
 s=Q(637,54)*n*n*(2*a+3*r)
 s+=Q(91,3)*(a**3*n+n*r*(2*a*a+4*a*r+4*r*r))
 s+=Q(1421,36)*(a*n*(2*a*r+4*r*r)+3*r*a*a*n)
 s+=14*(2*a**3*(a+2*r)*r+2*a*a*p*r+r*p*p)
 s+=Q(133,12)*(a**3*(a+2*r)*r+4*a*r*r*p+a*a*(2*a*a+4*r*r)*r)
 return -Q(4,7)*s
def rows(x,y,z):
 return [y**p*z**q for p,q in mm.powers]+[2*H(5,y,z)-2*(a+x)*H(4,y,z),y**4-y*y*z*z,y**5-3*y**4*z+2*y**3*z*z]
def target(x):
 u,v=(sum(c*n**i*a**j*x**k for (i,j,k),c in p.items()) for p in FORESTS)
 extra=[woods(n,a,x)+x*T6/n,u,-v]
 return mm.rhs(x)+[w-x*x/n*(p+q) for w,p,q in zip(extra,rows(x,a,x)[6:],rows(x,x,a)[6:])]
def solve(rows):
 basis={}
 for line in rows:
    v=list(map(Q,line))
    for pivot,b in basis.items():
      if v[pivot]:v=[p-v[pivot]*q for p,q in zip(v,b)]
    pivot=next((i for i,b in enumerate(v[:-1]) if b),None)
    if pivot is None:assert v[-1]==0
    else:basis[pivot]=[p/v[pivot] for p in v]
 return basis
def combination(e,terms):
 basis=solve(e)
 v=list(map(Q,terms))+[Q(0)]
 for pivot,b in basis.items():
    if v[pivot]:v=[p-v[pivot]*q for p,q in zip(v,b)]
 return v
ts=[t for t in cwr(range(6),3) if t[0] or t[1]==t[2]]
def setup():
 A=[[Q(0) for _ in ts]+[d[i]*b] for i in range(6) for b in target(r[i])]
 for j,t in enumerate(ts):
   for i,k,l in set(permutations(t)):
     for p,x in enumerate(rows(r[i],r[k],r[l])):
       A[9*i+p][j]+=x
 return A
FORESTS=[specialized(k) for k in (6,7)]
def exact():
 moments=mm.moments(Q(2))
 for j in range(6):
    assert sum(dx*(rx+Q(1,6))**j for rx,dx in zip(r,d))==moments[j]
 A=setup()
 assert len(ts)==41 and len(solve(A))==34
 for direction,g in [(1,'122 125 155 233 245 255 355'),(-1,'155 223 233 235 245 255 355')]:
    G=[tuple(map(int,t)) for t in g.split()]
    B=[list(row)+[Q(t==s) for s in G]+[Q(t==ts[-1])] for t,row in zip(ts,zip(*A))]
    basis=solve(B)
    coeff=[Q(0)]*(len(B[0])-1)+[-1]
    for pivot,b in reversed(list(basis.items())):coeff[pivot]=-sum(v*w for v,w in zip(b,coeff))
    assert all(mm.dot(row,coeff)==0 for row in B)
    assert min(direction*w for w in coeff[len(A):-1])>0
    assert sum(v*w[-1] for v,w in zip(coeff,A))==528
    print('W555=528 plus',g,*(str(i) for i in coeff[len(A):-1]))
    eq=A+[[Q(t==s) for t in ts]+[Q(0)] for s in G]
    assert len(solve(eq))==len(ts)
 print('All 41 allowed masses are uniquely fixed.')
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Run with assertions enabled')
 exact()
