"""Character, normalization and coloring checks for the two-axis test.

Run from the directory with CTblLib 1.3.11 data/ctomonst.tbl.
"""
from probe import *
from collections import Counter
import local_support as m
from molien import read, sym
from math import comb

def characters():
 assert read()[0]==m.P
 R=[1,m.D,842609326,m.F,36173193327999,m.A,251098487132187500,m.U,m.L]
 rows=[m.row_of_degree(d) for d in R]
 assert sum(R)==N
 def selfmul(v):return m.average(m.P,v,v)
 def fixed(v):return sum(Q(t*v[i],m.hcenter[0]) for i,t in zip(m.fusion,m.hcounts))
 assert all(fixed(v)==1 for v in rows)
 assert [sum(m.average(m.P,v,w) for v in rows[:i] for w in rows[:j]) for i,j in [(6,8),(8,8),(8,9),(9,9)]]==[25,34,35,37]
 assert selfmul(rows[-2])==2
 for d in m.chain[1:]+m.endpoints:
  j=5 if d in m.endpoints else m.chain.index(d)
  v=m.chars[d]
  assert m.average(v,sym[j])==m.average(v,*([m.P]*j))==1
  assert all(m.average(v,*([m.P]*k))==0 for k in range(j))
  assert m.average(v,m.P,m.chars[m.chain[j-1]])==1
 assert m.average(m.P,m.chars[m.F],m.chars[m.F])==1
 quotient=[i-1 for i in m.integers(m.data.split('ALF("2.B","B",')[1])]
 def baby(d):
  r,=[m.integers(q) for q in m.entries(m.table(m.data,'B')[2]) if q.startswith('['+str(d)+',')]
  return [r[i] for i in quotient]
 x,y,z=baby(1),baby(4371),baby(96255)
 w=[m.P[i]-a-b-c for i,a,b,c in zip(m.fusion,x,y,z)]
 assert w[0]==96256 and w[1]==-96256
 sub=[x,y,z,w]
 def pairing(u,v):return sum(Q(x*y,c) for x,y,c in zip(u,v,m.hcenter))
 assert [[pairing(v,u) for u in sub] for v in sub]==[list(v) for v in eye(4)]
 table=[[pairing([m.chars[d][i] for i in m.fusion],r) for r in sub] for d in m.endpoints]
 assert table==[[1,0,1,0],[0,1,1,0],[0,0,1,0],[0,0,1,1]]
 print('Multiplicity rows', [list(map(int,v)) for v in table])
 U,L=moments()
 weights=[n*l/L[0] for (_,_,n),l in zip(ROWS,L)]
 assert weights==[1,-81000,-1913625,14336000,110592000,-244944000,279936000,1003290624,-1161216000]
 assert all(sum(w*Q(p)**i*Q(r)**j for w,(p,r,n) in zip(weights,ROWS))==0
            for i,j in ((0,0),(1,0),(2,0),(3,0),(4,0),(0,1),(1,1),(2,1)))
 denom=sum(w*(Q(p,1024)-Q(1,192))**5 for w,(p,r,n) in zip(weights,ROWS))
 assert denom==Q(1913625,2**33)
 print('Alternating decagon weights',list(map(int,weights)),'denominator',denom)
 spectrum=[(1,13858),(196883,2697),(842609326,155),(18538750076,-7),(21296876,845),(19360062527,-1)]
 ordered=sum(d*Q(k,3)**10 for d,k in spectrum)
 assert ordered==Q(265232268652082437908619208372105851598792,59049)
 print('Ordered decagon norm squared',ordered)
 p=Q(15,128)/Q(47,192)
 assert p==Q(45,94) and p*Q(23,12)+(1-p)*Q(-1,24)==Q(43,48)
 print('Radial proportion',p,'on L, T_L = 43/48, T_3 = -1/24')

words=['ddxxdxx','dxdxdxx','dxdxxxxx','dxxdxxxx','dxxxdxxx','dxxxxxxxx','xxxxxxxxxx']
def colors(w):
 m=w.count('d')
 sizes=[1+(k=='d') for k in w]
 out=Counter()
 from itertools import combinations
 for chosen in combinations(range(10),5):
  i=0
  singles=[]
  for j,k in enumerate(sizes):
   q=sum(p in chosen for p in range(i,i+k))
   i+=k
   if k==2 and q!=1:break
   if k==1:singles.append((j,q))
  else:
   bad=[(b-a-1)%len(w) for (a,k),(b,l) in zip(singles,singles[1:]+singles[:1]) if k==l]
   if bad:
    assert min(bad)<=2
    out['cut']+=1
   else:out['alternating']+=1
   continue
  out['fork']+=1
 assert out['alternating']==2**(m+1) and sum(out.values())==comb(10,5)
 return out

def trace_tests():
 # These are only consistency checks in the small dihedral primary summands.
 z=witness()
 def cycle(t,w,Z):
  X,Y=t.x,t.y
  D=t.mul(X,Y)
  labels={'d':D,'x':X,'y':Y,'z':Z}
  T=eye(t.k)
  for c in w:T=opmul(T,t.L(labels[c]))
  return optrace(T)
 # Control. Differentiate the fifth primary trace at d in direction Z
 # and divide by five. The alternating term vanishes on repeated inputs.
 from independent_hexagon import trace
 def fifth(t,Z):
  d=t.mul(t.x,t.y)
  u=t.mul(d,d)
  v=t.mul(d,Z)
  return (Q(35,3)*(4*t.pair(v,t.mul(d,u))+t.pair(Z,t.mul(u,u)))+
          Q(215,9)*(2*t.pair(d,Z)*t.pair(d,u)+3*t.pair(d,d)*t.pair(Z,u)))
 small=sum(cycle(t,'zdddd',v) for t,v in zip(tables,split(z)))
 assert fifth(tables[0],tables[0].x)==Q(23,12)**4*trace(5)
 assert small and not sum(fifth(t,v) for t,v in zip(tables,split(z)))
 print('Control zdddd, dihedral subtotal',small,'actual ambient sum 0')
 for w in words:
  print(w,dict(colors(w)))
  if 'd' not in w:continue
  letters=iter('xy'*4)
  u='z'+''.join(next(letters) if c=='x' else 'd' for c in w[1:])
  test=[cycle(t,u,v) for t,v in zip(tables,split(z))]
  T=tables[0]
  assert test[0]==z[0]*Q(23,12)**9
  print(' ',u,'dihedral subtotal only',sum(test))

if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable assertions')
 characters()
 trace_tests()
