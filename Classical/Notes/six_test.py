# SPDX-License-Identifier: Apache-2.0
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from math import comb
def shell():
 for a,b in combinations(range(24),2):
  for r,t in product([-4,4],repeat=2):
   yield tuple(r*int(i==a)+t*int(i==b) for i in range(4)),1
 for bits in product(range(2),repeat=4):
  p=sum(bits)
  n=sum((-1)**i*comb(4-p,i)*[759,253,77,21,5][p+i] for i in range(5-p))
  for sig in product(*[((2,-2) if i else (0,)) for i in bits]):
   yield sig,n*(128>>p)
 for j in range(24):
  for s in product([1,-1],repeat=4):
   yield tuple(a*(3 if j==i else 1) for i,a in enumerate(s)),256
def moment():
 c=Counter();h=Counter()
 for (a,b,d,e),n in shell():
  j=(a+b)//2
  c[j]+=n
  h[j]+=n*sum(comb(10,k)*(-1)**(k//2)*(5*(a-b))**(10-k)*(d+7*e)**k for k in range(0,11,2))
 return c,h
if __name__=='__main__':print(moment())
def ev(x,m,k):
 power=2*m
 a=sum((-1)**i *comb(power,i)*x**((i+k)//2) for i in range(power+1) if (i+k)%2==0)
 return a/(1-x)**m
def blk(x,y):
 r=10
 def base(m):
  g=40+4*m*m+r*(1-y)*(7/y-7)-r*(r-1)*(1-y)**2/y
  return ev(x,m,0)*g+ev(x,m,1)*m*(14+2*r*(1-y)/y)+ev(x,m,-1)*m*(14-2*r*(1-y))
 tw=(2*base(4)+16*base(2)-18*base(0))*x**-8*y**-5*(1-y)**-10*F(4096,2**24)
 un=x**-4*(1-x)**-8*y**-10*F(1,4)
 return tw,un
def block(x,y):
 return [p+q+r*(x-1)**-16*(y-1)**-20 for p,q,r in zip(blk(x,y),blk(1-x,1-y),blk(x/(x-1),y/(y-1)))]
if __name__=='__main__':
 for x,y in [(F(2),F(2)),(F(3),F(3)),(F(2),F(3)),(F(3),F(4)),(F(3),F(5))]:
  print(x,y,block(x,y),sum(block(x,y)))
if __name__=='__main__':
 c,h=moment()
 assert sum(c.values())==196560
 assert h[2]==-8579249602560000
 assert [h[i]//h[2] for i in range(-2,3)]==[1,8,-18,8,1]
 assert all(h[i]==h[2]*v for i,v in zip(range(-2,3),[1,8,-18,8,1]))
 assert h[-4]==h[4]==0
 # The imaginary moments vanish by flipping both third and fourth coordinates.
 # After clearing denominators the left side has degree <=10.
 for y in map(F,range(2,13)):
  s=y-2
  val=y**10*(1-y)**10*sum(block(F(2),y))
  assert val == -s**6*(300+600*s+390*s*s+90*s**3+5*s**4)/4096
 print('order 6, leading coefficient',F(-75,1024*1024))
