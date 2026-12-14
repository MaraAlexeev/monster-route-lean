"""Exact dual witness for all words with at least one cherry."""
from pair import *
def flip(v):
 def swap(t,u):
  out=list(u)
  for i in range(t.n):out[(1-i)%t.n]=u[i]
  return tuple(out)
 return vec(swap(t,u) for t,u in zip(tables,split(v)))
def dualker(A):
 piv=eliminate(A)
 for t in sorted(set(range(len(A[0])))-{j for j,v in piv.values()}):
  x=list(eye(len(A[0]))[t])
  for j,v in reversed(list(piv.values())):x[j]=-dot(x,v)
  assert all(dot(x,v)==0 for v in A)
  yield tuple(x)
def multiply(a,b):return tuple(x*y for x,y in zip(a,b))
def moments():
 def cov(a,b):return sum(x*y*k for x,y,(_,_,k) in zip(a,b,ROWS))/N
 def res(x):
  for v in lower:x=add(x,scale(-cov(x,v)/cov(v,v),v))
  return x
 lower=[]
 for i,j in [(0,0),(1,0),(2,0),(0,1),(3,0),(1,1)]:lower.append(res([Q(p**i*r**j) for p,r,k in ROWS]))
 R=res([Q(p**4) for p,r,k in ROWS])
 S=res([Q(7,27)*(p**4+p*p*r) for p,r,k in ROWS])
 Z=Q(176,513)
 U=scale(Q(51151320973642007838720,1024**4),add(R,scale(-1/Z,S)))
 assert cov(U,U)==U[0]==47377503606648784400
 lower.extend([U,S])
 L=res([1]+[0]*8)
 L=scale(1/cov(L,L)*L[0],L)
 assert cov(L,L)==L[0]==49609712911192813665
 a=pair(x,y)
 assert cov(multiply(L,L),a)==Q(49,384)*L[0]
 assert cov(multiply(L,U),a)==Q(15,128)*L[0]
 return U,L
def witness():
 # Forest ranks using all (4,4) and (4,5) trees with marked slot.
 V,S=thru(4,5)
 low=V[4,4]
 tall=V[4,5]
 assert (len(low),len(tall))==(33,35)
 # P-valued kernel x Q_U(a,b), compressed on both sides.
 masks=list(dualker(tall))
 masks+=list(map(flip,masks))
 H=list(dualker(masks))
 assert len(H)==34 and len(eliminate(H+low))==34
 assert len(eliminate([add(w,flip(w)) for w in low]))==21
 assert len(eliminate([add(w,flip(w)) for w in H]))==22
 U,L=moments()
 # Compute the projection onto H, then subtract its projection to low.
 # The two subspaces differ by a line, so only this direction is needed.
 constraints=[tuple(inner(v,u) for u in H) for v in low]
 coeff,=dualker(constraints)
 r=combine(coeff,H)
 assert all(inner(r,v)==0 for v in low)
 assert flip(r)==r
 # Remainder of coordinate multiplication in U x U. Traces weighted
 # by the orbit sizes (common factor N cancels in the normalization).
 X=op(U,x)
 B=scale(inner(r,X)/inner(r,r),r)
 assert any(B)
 assert inner(B,B)/N/U[0]==Q(81675,682496)
 assert inner(B,X)==inner(B,B)==inner(B,op(U,y))
 probe=scale(1/inner(B,B),op([k for _,_,k in ROWS],B))
 assert dot(probe,vec(combine(v,t.pg) for t,v in zip(tables,split(X))))==1
 assert inner(B,op(L,x))==inner(B,op(L,y))==0
 print('rank(4,4), rank(4,5), intersection',len(low),len(tall),len(H))
 print('Measured U-coordinate remainder, squared norm/N',inner(B,B)/N/U[0])
 print('Probe (one test vector per class)')
 for t,u in zip(types,split(probe)):print(t,*u)
 return probe
if __name__=='__main__':witness()
