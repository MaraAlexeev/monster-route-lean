"""Rational checks for cubic annihilation and the inverse. Standalone."""
from fractions import Fraction as Q
from itertools import product

N=564
r=92
R=Q(r+2,3)
labels=[0,1,8,R]
mult=[96255,96256,4371,1]
def tr(p): return sum(d*p(t) for d,t in zip(mult,labels))
def v(t): return 3*t-2
def h(t): return t*(t-1)*(t-8)
def T(a,b,c): return 17-a-(b+c-5)**2
def poly(c,t): return sum(w*t**i for i,w in enumerate(c))
assert [tr(lambda t:v(t)**i) for i in range(6)]==[
 196883,0,Q(13858,3)*N,899*N*r,Q(644,3)*r**2*N+Q(2050,9)*N**2,
 Q(175,3)*r**3*N+Q(1075,9)*r*N**2]
assert h(R)/N==Q(3185,81)
assert h(R)/N/(R-16)==Q(3185,1242)
for t in labels:
 assert 6*(t-16)*(-t*t-7*t-120+(t==R)*N*Q(3185,1242))==11520
assert tr(lambda t:t*((t-1)*(t-8))**2)==R*((R-1)*(R-8))**2
print('spectral polynomial and inverse passed')
def radial(n):
 def coeff(g):
  return [g(0),g(1)-g(0)-Q(g(8)-8*g(1)+7*g(0),56),Q(g(8)-8*g(1)+7*g(0),56)]
 A=coeff(lambda t:v(t)*T(R,t,t)*R**n)
 B=coeff(lambda t:v(t)*T(t,R,t)*t**n)
 d=(r*T(R,R,R)*R**n-poly(A,R)-2*poly(B,R))/N**2
 return A,B,d
A,B,d=radial(1)
for a in [0,1]:print('radial',a,*[[str(x) for x in y] for y in radial(a)[:2]],radial(a)[2])
assert -(A[2]+2*B[2])/(9*N)==Q(134,81)
assert d==-Q(1148,243)
M2=Q(r**2,N)
assert (Q(10,81)*M2-Q(134,81))*M2<-d
print('exclusion at infinity passed, margin',-d-(Q(10,81)*M2-Q(134,81))*M2)

# Trace(F_y V^j F_y V^k) on a formal transverse row of V-eigenvalue z
# up to j+k=3. The three-x two-y fifth moments use the cyclic formula.
def fifth(word,z):
 def pair(i,j):return [(r,0),(0,z),(Q(z,N),0)][i+j]
 def tree(i,j,k,l,m):
  a,b=pair(i,j); c,d=pair(l,m)
  return z*(a*d+b*c) if k else N*r*a*c+z*b*d
 def metric(i,j,k,l,m):
  return [N,0,1][i+j]*[N*r,0,z,0][k+l+m]
 def cyclic(i,j,k,l,m):
  return (Q(89,3)*tree(i,j,k,l,m)+4*tree(i,l,k,j,m)
          -22*tree(i,m,k,j,l)+Q(185,9)*metric(i,j,k,l,m)+Q(10,3)*metric(i,k,j,l,m))
 return sum(cyclic(*(word[i:]+word[:i])) for i in range(5))
def row(j,k,z):
 if j<k:return row(k,j,z)
 return {(0,0):Q(13858,3),(1,0):899*z,
 (2,0):Q(496,3)*(r*z+z*z)-116*z*z+Q(965,9)*N,
 (1,1):Q(992,3)*z*z-116*r*z+Q(40,3)*N,
 (3,0):fifth([0,0,0,1,1],z),
 (2,1):fifth([0,0,1,0,1],z)}[j,k]

def moment(i,j,k):
 i,j,k=sorted([i,j,k],reverse=True)
 return (Q(r**i,N)*tr(lambda t:v(t)**(j+k+2))+
   sum(d*v(t)**i*row(j,k,v(t)) for t,d in zip(labels[:-1],mult[:-1])))

# T and H_j in terms of V_j, evaluating <Tf,H1 Tf> by total symmetry.
H={(1,0,0):Q(1,3),(0,0,0):Q(2,3)}
U={(0,0,0):Q(26,9),(1,0,0):-Q(1,3),(0,1,0):Q(22,9),(0,0,1):Q(22,9),
 (0,2,0):-Q(1,9),(0,0,2):-Q(1,9),(0,1,1):-Q(2,9)}
for a,b,c in product(range(3),repeat=3):
 assert sum(w*v(a)**i*v(b)**j*v(c)**k for (i,j,k),w in U.items())==T(a,b,c)
total=sum(H[i]*U[j]*U[k]*moment(*(sum(z) for z in zip(i,j,k))) for i,j,k in product(H,U,U))
radialpart=tr(lambda t:v(t)*(poly(A,t)*T(R,t,t)+2*poly(B,t)*T(t,R,t)))/N+d*r*N*T(R,R,R)
print('total and radial contraction',total,radialpart)
assert total==radialpart
