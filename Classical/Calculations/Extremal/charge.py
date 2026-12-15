# SPDX-License-Identifier: Apache-2.0
from functools import lru_cache as memo
from sympy import Matrix, Rational as Q, factor, symbols

c=symbols('c')
def parts(n,m=1,q=100):
 if n==0:yield (); return
 for i in range(min(n,q),m-1,-1):
  for tail in parts(n-i,m,i): yield (i,)+tail
@memo(None)
def gram(h,p,t):
 if sum(p)!=sum(t):return 0
 if not p:return 1
 return ent(h,p[1:],p[0],(),t)
@memo(None)
def ent(h,p,a,prefix,t):
 if not t:return 0
 b=t[0]
 v=ent(h,p,a,prefix+(b,),t[1:])
 if a==b:return v+(2*a*(h+sum(t[1:]))+c*Q(a**3-a,12))*gram(h,p,prefix+t[1:])
 if a<b:return v+(a+b)*gram(h,p,prefix+(b-a,)+t[1:])
 return v+(a+b)*ent(h,p,a-b,prefix,t[1:])
@memo(None)
def g(n,h):
 pp=list(parts(n-h,1 if h else 2))
 def mult(i,p):return (i+p[0]-2)*mult(i-p[0],p[1:]) if p else 1
 z=Matrix([mult(n,p) for p in pp])
 l=Matrix([[gram(h,p,t) for t in pp] for p in pp])
 assert l==l.T
 print("det",n,h,factor(l.det()))
 if not pp:return 0
 return (z.T*l.inv()*z)[0]
if __name__=='__main__':
 assert __debug__
 for h,expected in [
   (0,8*(c**2-55*c+748)/((2*c-1)*(5*c+22)*(7*c+68))),
   (2,c*(5*c**2-572*c+11220)/(2*(c+15)*(5*c+44)*(35*c-34))),
   (4,2*(40-c)/(9*(c+24))),
   (6,1)]:
  coeff=factor(g(6,h)-(3*g(4,h) if h<=4 else 0)+(2*g(2,h) if h<=2 else 0))
  print("coefficient",h,coeff)
  assert factor(coeff-expected)==0
 assert factor(g(5,3)-2+2*(c-25)/(7*c+114))==0
