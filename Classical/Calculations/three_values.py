# SPDX-License-Identifier: Apache-2.0
"""Three transverse eigenvalues. Exact elimination and integer sieve.
PYTHONPATH=../weight-two-sympy python3 -B three_values.py
"""
from itertools import permutations
from math import gcd
import sympy as S

s,z,w,p,q=S.symbols("s z w p q")
n=196882
R=S.Rational
A=R(13858,3)
assert not (A*A/R(2050,9)).is_integer  # zero stationary value
M=[n,-s,A*s-s**2,899*s**2-s**3,(R(644,3)*s+R(2050,9))*s**2-s**4,
   (R(175,3)*s+R(1075,9))*s**3-s**5]
H=S.Matrix(3,3,lambda i,j:M[i+j])
det=H.det()
assert S.expand(det+92*s**3*(2343*s+6724)*(8319*s-526604)/3)==0
assert 8319*16<526604
# The primitive node polynomial is in Z[s,z]. Its leading coefficient
# is nonzero for the whole required range, by the determinant test.
sol=H.adjugate()*S.Matrix(M[3:])
P=S.primitive(S.cancel((det*z**3-sum(k*z**i for i,k in enumerate(sol)))/s**3),z,s)[1]
a,b,c,d=S.Poly(P,z).all_coeffs()
assert S.cancel(a*s**3/det).is_Rational and a!=0
# Apply the moment functional to P(X)/(X-z) at each root z.
J=w*P.diff(z)-(a*M[2]+(b+a*z)*M[1]+(c+b*z+a*z*z)*M[0])
C=S.resultant(P,J,z)
content,F=S.primitive(C,w)
L,L2,U,V=S.Poly(F,w).all_coeffs()
assert S.expand(L2+n*L)==0
assert S.degree(F,s)==7 and S.degree(F,w)==3
# A vanishing content cannot mask a physical specialization, since
# the unnormalized leading coefficient is a product of nonzero derivatives.
assert S.expand(content*F-C)==0
implicit=S.primitive(S.resultant(U-L*p,V+L*q,s),p,q)[1]
poly=[(i,j,int(c)) for (i,j),c in S.Poly(implicit,p,q,domain=S.ZZ).terms()]
assert S.total_degree(implicit,p,q)==7 and len(poly)==36
print('Transverse nodes, multiplicities, plane curve verified.')

def possible(mod):
    """All ordered residue pairs from the implicit equation."""
    reduced=[(i,j,c%mod) for i,j,c in poly]
    pairs=set()
    for x in range(mod):
        for y in range(x,mod):
            z=(n-x-y)%mod
            if z<y:
                continue
            u=(x*y+x*z+y*z)%mod
            v=x*y*z%mod
            pu=[pow(u,i,mod) for i in range(8)]
            pv=[pow(v,i,mod) for i in range(8)]
            if sum(c*pu[i]*pv[j] for i,j,c in reduced)%mod==0:
                pairs.update((a,b) for a,b,_ in permutations((x,y,z)))
    return pairs

r1,r2=449,457
assert gcd(r1,r2)==1 and r1*r2>n
l1,l2=possible(r1),possible(r2)
print("Residue pairs",len(l1),len(l2))
inv=pow(r1,-1,r2)
def crt(u,v):
    return u+r1*((v-u)*inv%r2)

hits=[]
count=0
for x1,y1 in l1:
    for x2,y2 in l2:
        x=crt(x1,x2)
        if not 1<=x<=n//3:
            continue
        y=crt(y1,y2)
        z=n-x-y
        if not x<=y<=z:
            continue
        count+=1
        u=x*y+x*z+y*z
        v=x*y*z
        if sum(c*(u**i)*(v**j) for i,j,c in poly)==0:
            hits.append((x,y,z))
print('Exact trials',count,'survivors',hits)
assert len(hits)==1
x,y,z=hits[0]
u=x*y+x*z+y*z
v=x*y*z
G=S.Poly(S.gcd(U-L*u,V+L*v),s,domain=S.QQ).monic()
print("Monic gcd",G.as_expr())
assert G.as_expr()==s-R(2116,141)
assert hits==[(4371,96255,96256)]
nodes=[R(92*k,564) for k in [22,-2,1]]
for i in range(6):
    assert S.sympify(M[i]).subs(s,R(2116,141))==sum(f*t**i for f,t in zip(hits[0],nodes))
print("All six moments confirmed at the survivor.")
