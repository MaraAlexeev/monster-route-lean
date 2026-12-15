# SPDX-License-Identifier: Apache-2.0
"""Rational checks for MaximumGap.md. Python standard library, assertions on."""
from fractions import Fraction as Q
from pathlib import Path
from math import comb
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'AxisMoments'))
import mixed_maximum as m

c0,c1=Q(259,50),Q(26,5)
r,s=Q(4,15),Q(3,5)
A=(1-r)**2*(1-s)**2
P=lambda x:x*(x-r)**2*(x-s)**2/A
G=lambda x:A*P(x)*(1-x)*(Q(227,100)-x)
def kernel(x,y):return [1,x+y,x*x+y*y,x*y,x**3+y**3,x*y*(x+y),(x-y)**4,x*y*(x-y)**2]
B=[Q(i,10000) for i in [-5870,21347,-125370,153786,196836,-161772,-88651,-336869]]
def pair(u,v):return sum(a*b for a,b in zip(u,v))
def major(x):return Q(3,1000)+x*(20*x-7)**2/169

def row(c,h):
 old=m.n,m.b
 m.n=c*(24-c)/48;m.b=2-c/6
 a=c/12
 p,q,v,x,w,y=m.rhs(h-a)
 m.n,m.b=old
 t=h*(2-h)
 D,G=[t*(72+108*t),t*(8-40*h+36*h*h+168*a+72*a*h+288*a*a)]
 for z in [0,2]:
  i,j=kernel(z,h)[6:]
  f=4*(h if z==2 else 2-h)**2/(c if z==2 else 24-c)
  D-=i*f;G-=j*f
 return [p,2*(q+a*p),2*(v+2*a*q+a*a*p),x+2*a*q+a*a*p,2*(w+3*a*v+3*a*a*q+a**3*p),2*(y+a*(v+2*x)+3*a*a*q+a**3*p),D,G]

# Univariate value grid to Bernstein coefficients, by Lagrange interpolation.
def bern(u):
 n=len(u)-1
 a=[Q(0)]*(n+1)
 if not n:return u
 X=[Q(j,n) for j in range(n+1)]
 for x,f in zip(X,u):
  for j,v in enumerate(m.lagrange(X,x)):a[j]+=v*f
 return [sum(a[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]

def split(v):
 w,z=[],[]
 while v:
  w.append(v[0]);z.append(v[-1])
  v=[(a+b)/2 for a,b in zip(v,v[1:])]
 return w,z[::-1]
def transpose(M):return list(map(list,zip(*M)))
def certify(H,depth=0):
 if min(map(min,H))>=0:return 1
 assert depth<30 and min(H[0][0],H[-1][-1],H[0][-1],H[-1][0])>=0,(depth,float(min(map(min,H))))
 if len(H[0])==1 or (len(H)>1 and depth%2==1):
  H=transpose(H)
 return sum(certify(list(G),depth+1) for G in zip(*(split(r) for r in H)))
def grid(name,F,n,m=0):
 H=[[F(Q(i,n),Q(j,m) if m else Q(0)) for j in range(m+1)] for i in range(n+1)]
 print(name,certify([bern(r) for r in transpose([bern(r) for r in H])]),'rectangles')

def test():
 grid("p",lambda x,_:1-P(x),5)
 grid("major",lambda x,_:major(x)-P(x),5)
 grid("pointwise",lambda x,y:P(x)*P(y)+180*(G(x)+G(y))-pair(B,kernel(x,y)),7,7)
 def C(u):return c0+(c1-c0)*u
 def score(u,h):
  c=C(u)
  return c*(24-c)*(pair(B,row(c,h))-108+500*(1-h))
 def marginal(u,h):
  c=C(u)
  t=row(c,h)
  return c*(24-c)*(950-Q(3,1000)*t[0]-(400*t[4]-280*t[2]+49*t[1])/338)
 grid("score",score,7,6)
 grid("marginal",marginal,7,6)
 grid("slack",lambda u,_:Q(167,100)-m.bound(C(u)),7)
 F=m.mul([0,1],[-r,1],[-r,1],[-s,1],[-s,1])
 grid("mass",lambda u,_:pair(m.moments(C(u)),F)/A-12680,5)
 O=Q(167,100)
 H=O/(A*Q(127,100))
 a=108-(500*H+360*950*O)/12680
 b=(Q(9,4)*H+3)*8/c0
 assert a>b
 print(float(H),float(a),float(b))
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Keep assertions on')
 test()
