"""Two-axis tables and scalar or vector kernels in primary coordinates."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
REF=Path(__file__).resolve().parents[2]/'../AxisMoments'
sys.path.insert(0,str(REF))
from check_axes import ROWS,N
types=('1A','2A','2B','3A','3C','4A','4B','5A','6A')
def add(*x):return tuple(map(sum,zip(*x)))
def scale(a,v):return tuple(a*t for t in v)
def combine(l,A):return tuple(map(sum,zip(*(scale(x,a) for x,a in zip(l,A)))))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def columns(A):return tuple(zip(*A))
def opmul(A,B):return tuple(combine(b,A) for b in B)
def optrace(A):return sum(a[i] for i,a in enumerate(A))
def eye(k):return tuple(tuple(Q(int(i==j)) for j in range(k)) for i in range(k))
def eliminate(X,p=None):
 piv={}
 for i,row in enumerate(X):
  v=list(row)
  if p:v=[(x.numerator*pow(x.denominator,-1,p))%p for x in v]
  for j,(k,w) in piv.items():
   if v[k]:
    v=[a-v[k]*b for a,b in zip(v,w)]
    if p:v=[x%p for x in v]
  if any(v):
   k=next(j for j,a in enumerate(v) if a)
   piv[i]=(k,[(a*pow(v[k],-1,p))%p for a in v] if p else [Q(a,v[k]) for a in v])
 return piv

class NS:
 def __init__(self,typ):
  # J. McInroy, Axial algebras, Table 3 (norm-one axes, halved product).
  # https://www.people.maths.bris.ac.uk/~jm13603/docs/Axial_algebras.pdf#page=22
  self.typ=typ
  n=self.n=int(typ[0])
  k=self.k=([1,3,2,4,3,5,5,6,8][types.index(typ)])
  self.axes=list(range(n))+([n] if typ in ('2A','4B','6A') else [])
  B=self.B=eye(k)
  z=self.zero=scale(0,B[0])
  S=add(*B[:n])
  def mul(i,j):
   if i==j:
    if typ=='5A' and i==n:return scale(Q(175,524288),S)
    return B[i]
   if i>j:return mul(j,i)
   a,b=B[i],B[j]
   if i==n:return z
   if j>=n:
    if j==n and i in self.axes and j in self.axes:return scale(Q(1,8),add(a,b,scale(-1,B[(i+n//2)%n])))
    if typ in ('3A','6A'):
     r=n//3
     return add(scale(Q(1,9),add(scale(2,a),scale(-1,B[(i+r)%n]),scale(-1,B[(i-r)%n]))),scale(Q(5,32),b))
    if typ=='4A':
     return scale(Q(1,16),add(scale(5,a),scale(-2,B[(i+1)%n]),scale(-2,B[(i-1)%n]),scale(-1,B[(i+2)%n]),scale(3,b)))
    if typ=='5A':
     return add(scale(Q(7,4096),add(B[(i+1)%n],B[(i-1)%n],scale(-1,B[(i+2)%n]),scale(-1,B[(i-2)%n]))),scale(Q(7,32),b))
    raise ValueError((typ,i,j))
   d=min(j-i,n-j+i)
   if d*2==n:
    if typ in ('4A','2B'):return z
    return scale(Q(1,8),add(a,b,scale(-1,B[n])))
   if (typ=='3A') or (typ=='6A' and d==2):
    return add(scale(Q(1,32),add(scale(2,a),scale(2,b),B[(2*j-i)%n])),scale(Q(-135,2048),B[-1]))
   if typ=='3C':return scale(Q(1,64),add(scale(2,a),scale(2,b),scale(-1,S)))
   if typ=='4A':return scale(Q(1,64),add(scale(2,a),scale(2,b),S,scale(-3,B[-1])))
   if typ=='5A':return add(scale(Q(1,128),add(scale(4,a),scale(4,b),scale(-1,S))),scale(3-2*d,B[-1]))
   if typ in ('4B','6A'):
    v=scale(Q(1,64),add(scale(2,a),scale(2,b),scale(-1,S),B[n]))
    return v if typ=='4B' else add(v,scale(Q(45,2048),B[-1]))
   raise ValueError((typ,i,j))
  self.C=tuple(tuple(mul(i,j) for i in range(k))for j in range(k))
  self.h=tuple(Q(0) if i==n and typ=='5A' else Q(8,5) if i==k-1 and typ in ('3A','6A') else Q(2) if i==n and typ=='4A' else Q(1) for i in range(k))
  self.g=tuple(tuple(dot(self.h,mul(i,j)) for i in range(k)) for j in range(k))
  self.pg=tuple(tuple(self.g[i][j]/4-self.h[i]*self.h[j]/192 for i in range(k)) for j in range(k))
  for i,j,r in product(range(k),repeat=3): assert dot(self.g[i],mul(j,r))==dot(self.g[j],mul(i,r)),(typ,i,j,r)
  self.pC=tuple(tuple(add(scale(2,mul(i,j)),scale(-self.h[i]/24,B[j]),scale(-self.h[j]/24,B[i])) for i in range(k)) for j in range(k))
  for i,j,r in product(range(k),repeat=3): assert dot(self.pg[i],self.pC[j][r])==dot(self.pg[j],self.pC[i][r])
  assert len(eliminate(self.pg))==k
  self.x,self.y=B[0],B[1%n]
  assert self.pair(self.x,self.y)==Q(ROWS[types.index(typ)][0],1024)-Q(1,192)
 def pair(self,x,y):return dot(x,combine(y,self.pg))
 def mul(self,x,y):return combine(y,tuple(combine(x,c) for c in self.pC))
 def L(self,x):return tuple(self.mul(x,y) for y in self.B)

tables=tuple(NS(t) for t in types)
def vec(x):return tuple(b for a in x for b in a)
sizes=[0]
for t in tables:sizes.append(sizes[-1]+t.k)
def split(v):return [v[i:j] for i,j in zip(sizes,sizes[1:])]
x=vec(t.x for t in tables)
y=vec(t.y for t in tables)
def mul(x,y):return vec(t.mul(u,v) for t,u,v in zip(tables,split(x),split(y)))
def pair(x,y):return tuple(t.pair(u,v) for t,u,v in zip(tables,split(x),split(y)))
def op(s,x):return vec(scale(q,u) for q,u in zip(s,split(x)))
def inner(x,y):return sum(z*n for z,(_,_,n) in zip(pair(x,y),ROWS))
def thru(i,j):
 """Dynamic programming over forests. v holds the P-valued rows,
 s the scalar rows. Indices count red and blue input leaves."""
 v={(1,0):[x],(0,1):[y]}
 s={}
 for d in range(2,i+j+1):
  for a in range(max(0,d-j),min(i,d)+1):
   b=d-a
   tensors=[]
   scalars=[]
   for (l,r),left in v.items():
    if (a-l,b-r) not in v:continue
    if l+r>d/2:continue
    for u,w in product(left,v[a-l,b-r]):
     tensors.append(mul(u,w));scalars.append(pair(u,w))
   for (l,r),left in s.items():
    if (a-l,b-r) not in v:continue
    for u,w in product(left,v[a-l,b-r]):tensors.append(op(u,w))
   v[a,b]=[tensors[t] for t in eliminate(tensors)]
   s[a,b]=[scalars[t] for t in eliminate(scalars)]
 return v,s
if __name__=='__main__':
 v,s=thru(5,5)
 for a,b in v:
  if a>b or a*b==0:continue
  print(a,b,len(v[a,b]),len(eliminate([z for (i,j),W in v.items() if i<=a and j<=b for z in W])))
