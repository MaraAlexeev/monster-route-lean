# SPDX-License-Identifier: Apache-2.0
import sympy as S
s,z,w=S.symbols("s z w")
n=196882
M=[n,-s,S.Rational(13858,3)*s-s**2,899*s**2-s**3,(S.Rational(644,3)*s+S.Rational(2050,9))*s**2-s**4,(S.Rational(175,3)*s+S.Rational(1075,9))*s**3-s**5]
H=S.Matrix(3,3,lambda i,j:M[i+j])
print("det",S.factor(H.det()))
sol=H.adjugate()*S.Matrix(M[3:])
P=S.factor(H.det()*z**3-sum(k*z**i for i,k in enumerate(sol)))
P=S.primitive(S.cancel(P/s**3),z,s)[1]
print("nodes",P)
# multiplicity = [M2 - (sum roots - z) M1 + (e2-e1 z+z²) M0] / (3z²-2e1 z+e2)
Z=S.Poly(P,z)
a,b,c,d=Z.all_coeffs()
A=S.expand(w*P.diff(z) - a*M[2]-(b+a*z)*M[1]-(c+b*z+a*z*z)*M[0])
F=S.primitive(S.resultant(P,A,z),w)[1]
print("weights",S.degree(F,s), S.degree(F,w))
print([S.factor(x) for x in S.Poly(F,w).all_coeffs()])
for W in (4371,96255,96256):
 print(W,S.factor(F.subs(w,W)))
L,_,U,V=S.Poly(F,w).all_coeffs()
p,q=S.symbols('p q')
I=S.primitive(S.resultant(U-L*p,V+L*q,s),p,q)[1]
print("terms",len(S.Poly(I,p,q).terms()),S.total_degree(I,p,q))
print("zero at known",I.subs({p:4371*(96255+96256)+96255*96256,q:4371*96255*96256}))
poly=[(i,j,int(c)) for (i,j),c in S.Poly(I,p,q).terms()]
def possible(r):
 pp=[(i,j,c%r) for i,j,c in poly]
 R=[]
 for x in range(r):
  for y in range(x,r):
   z=(n-x-y)%r
   if z<y: continue
   u=(x*(y+z)+y*z)%r
   v=x*y*z%r
   U=[pow(u,i,r) for i in range(8)]
   V=[pow(v,i,r) for i in range(8)]
   if sum(c*U[i]*V[j] for i,j,c in pp)%r==0:
    R.extend([(a,b) for a,b,c in set(__import__('itertools').permutations([x,y,z]))])
 return R
r1=449;r2=457
l1=possible(r1);l2=possible(r2)
print(len(l1),len(l2),r1*r2)
def crt(x,y):return x+r1*((y-x)*pow(r1,-1,r2)%r2)
possibleexact=[]
cnt=0
for x1,y1 in l1:
 for x2,y2 in l2:
  x=crt(x1,x2)
  if x<1 or x>n//3:continue
  y=crt(y1,y2)
  z=n-x-y
  if z<y or y<x:continue
  cnt+=1
  u=x*y+x*z+y*z
  v=x*y*z
  if sum(c*(u**i)*(v**j) for i,j,c in poly)==0:possibleexact.append((x,y,z))
print("trials",cnt,possibleexact[:20],len(possibleexact))
