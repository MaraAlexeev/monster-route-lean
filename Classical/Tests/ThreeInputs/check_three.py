"""Independent contraction using rooted binary trees, not a preassembled trace formula."""
import sympy as s
from itertools import permutations
x,cub,norm,j,G,D,E,L=s.symbols('x beta b j G D E L')
c=s.Rational(10,87);d=s.Rational(788,29);m=c+d*x*x;n=c*cub+d*x*m
h=c*norm+d*x*n
def pair(a,b):return ''.join(sorted((a,b)))
def g(a,b):
 if 'z' in (a,b):return int(a==b)
 return {'uu':1,'uv':cub,'uw':norm,'vv':norm,'vw':G}[pair(a,b)]
def p(a):return {'u':x,'v':m,'w':n}[a]
def phi2(a,b):return {'uu':m,'uv':n,'uw':h,'vv':j}[pair(a,b)]
def phi3(a,b,r): # z*z against a*(b*r)
 v={'u':{'uu':n,'uv':h,'uw':D,'vv':L},'v':{'uu':j,'uv':E},'w':{'uu':E}}
 return v[a][pair(b,r)]
def tri(a,b,t):
 if 'z' in (a,b,t):
  if (a,b,t).count('z')==1:return 0
  return p(next(a for a in (a,b,t) if a!='z'))
 return {'uuu':cub,'uuv':norm,'uuw':G,'uvv':G}[''.join(sorted((a,b,t)))]
def tree(*slots):
 # central index and two outside edges
 r=slots[0]
 b=list(slots[1:3]);d=list(slots[3:])
 if b.count('z')<d.count('z'):b,d=d,b
 if b.count('z')==2:return phi3(r,*d)
 b.remove('z')
 if r=='z':return p(*b)*phi2(*d)
 d.remove('z')
 return p(*b)*p(*d)*p(r)
def fourth(a,b,c,d):
 # symmetric sum over adjacent partitions with correction for opposite
 out=0
 for B,C,D,mul,met in [(b,c,d,1488,965),(c,b,d,-1044,120),(d,b,c,1488,965)]:
  st=[a,B,C,D];st.remove('z');st.remove('z')
  out+=met*g(a,B)*g(C,D)+mul*(phi2(*st) if g(a,B)*g(C,D)!=0 else p(st[0])*p(st[1]))
 return out
def fifth(*q):
 out=0
 for i in range(5):
  # Rotate until middle vertex is first, lay out others around the circle
  r,a,b,c,d=q[i:]+q[:i]
  out+=267*tree(r,a,b,c,d)+36*tree(r,b,d,a,c)-198*tree(r,b,c,d,a)
  out+=185*g(r,a)*tri(b,c,d)+30*g(r,b)*tri(a,c,d)
 return out
def process(a,b,t):
 return s.expand((fifth(a,'z',b,'z',t)-p(a)*fourth('z',b,'z',t)-p(b)*fourth(a,'z','z',t)+8091*p(a)*p(b)*p(t))/9)
base=[process(*k) for k in ('uuu','uuv','uvu')]
A,B=s.linear_eq_to_matrix(base,[cub,norm,j])
print('constant determinant',s.factor(A.det()))
sol=dict(zip([cub,norm,j],A.inv()*B))
print({k:s.factor(v) for k,v in sol.items()})
extra=sum(scale*process(*k) for scale,k in zip([-4,-9,11,2],['uuw','uwu','uvv','vuv']))
reduced=s.factor(extra.subs(sol))
print('combination',reduced)
assert reduced==-s.Rational(84456,4205)*x*(564*x**2-1)*(2343*x**2+25)
t=s.factor((j-m*m+norm/3).subs(sol).subs(x,0))
assert t==-s.Rational(28,841)
print('Norton at zero',t)
for f in [cub-92*x,norm-cub**2]:
 assert s.rem(f.subs(sol),564*x*x-1,x)==0
