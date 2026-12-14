from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
S={s*k*b for s in [1,-1] for b in [1,8,64] for k in [1,2,3]}
assert len(S)==18
assert max(Counter(i-j for i in S for j in S if i!=j).values())==4
assert 4<18/3
assert 18*F(13858,54)**2 != F(2050,9)
for n in [196883,196882]:
 assert 40*sum(i*i for i in S if i>0)*384**2 < 16*n*n
for seq in product([0,1],repeat=3):
 l=list(seq)
 for i in range(7):
  l.append(l[i]^l[i+1])
 assert l[:3]==l[-3:]
 assert sum(l[:7])==4*bool(any(seq))
 for b in [8,64]:
  assert all(not(l[i]^l[(i+b)%7]^l[(i+3*b)%7]) for i in range(7))
for n in [196883,196882]:print('cyclic length',n,'nonidentity signs',7 if n%7==0 else 0)
def matching(a):
 cells={(i+1,j+1) for i,b in enumerate(a) for j in range(b)}
 ans=[]
 while cells:
  i,j=max(cells);ans.append((i,j))
  cells={(s,t) for s,t in cells if s!=i and t!=j}
 return ans
count=0
for b in combinations_with_replacement(range(9),8):
 a=b[::-1]
 m=matching(a)
 t=max(t for t in range(9) if all(a[i]>=t-i for i in range(t)))
 assert len(m)==t and sum(a)<=8*t and sum(i+j for i,j in m)>=sum(a)+t
 count+=1
print('partition diagrams',count)
assert count==12870
assert 2*max(196883-96256,98491)+3==201257
