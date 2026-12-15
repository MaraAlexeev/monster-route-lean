# SPDX-License-Identifier: Apache-2.0
"""Independent verification of SpectrumPI via primary traces and scalar visits."""
import sympy as s
from itertools import combinations,product
from functools import lru_cache
Q=s.Rational
u,t,D,H,L=s.symbols('u t D H L')   # H = ||p²-up||²
r=u-Q(1,3)
gram=s.Matrix([[1-3*t**2,3*r*t,0],[3*r*t,r,D],[0,D,H]])
z=s.Matrix([1,0,0]); y=s.Matrix([0,1,0])
def g(a,b):
    return (a.T*gram*b)[0]
@lru_cache(None)
def prod(a,b):
    if a==b=='z':return y-2*t*z
    if a==b=='y':return (r-Q(1,3))*y+s.Matrix([0,0,1])
    return r*z-t*y
def single(a):
    return z if a=='z' else y
def multiply(p,b):
    assert p[2]==0
    return p[0]*prod('z',b)+p[1]*prod('y',b)
def chain(word):
    a,b,*rem=word
    if not rem:return g(single(a),single(b))
    c=rem.pop(0)
    if not rem:return g(prod(a,b),single(c))
    d=rem.pop(0)
    if not rem:return g(prod(a,b),prod(c,d))
    e,=rem
    p=prod(a,b);q=prod(d,e)
    return g(multiply(p,c),q) if p[2]==0 else g(p,multiply(q,c))
def primary(w):
    if len(w)==1:return 0
    if len(w)==2:return Q(13858,3)*chain(w)
    if len(w)==3:return 899*chain(w)
    h=lambda i:chain(''.join(w[int(j)-1] for j in i))
    if len(w)==4:
        return Q(496,3)*(h('1234')+h('1423'))-116*h('1324')+Q(965,9)*(h('12')*h('34')+h('14')*h('23'))+Q(40,3)*h('13')*h('24')
    assert len(w)==5
    total=0
    for _ in range(5):
        total+=Q(89,3)*h('12345')+4*h('14325')-22*h('15324')+Q(185,9)*h('12')*h('345')+Q(10,3)*h('13')*h('245')
        w=w[1:]+w[:1]
    return total
@lru_cache(None)
def full(w):
    if not w:return 196884
    n=len(w)
    total=primary(w)
    for k in range(1,n//2+1):
        for cuts in combinations(range(n),k):
            arcs=tuple((w+w)[a:b] for a,b in zip(cuts,cuts[1:]+(n+cuts[0],)))
            if min(map(len,arcs))>=2:
                total+=Q(1,3**k)*s.prod(chain(arc) for arc in arcs)
    return s.expand(total)
def tr(*args):
    return s.expand(sum(s.prod(a for _,a in choice)*full(''.join(k for k,_ in choice)) for choice in product(*(a.items() for a in args))))
def eq(a,b):
    assert s.expand(a-b)==0,s.expand(a-b)
K={'y':1,'zz':2,'z':4*t,'':2*t*t-r}
B={'z':1,'yz':18}
Bt={'z':1,'zy':18}
X={'z':1,'':t}
S={'':-Q(1,1000),'y':Q(1,125),'zz':Q(7,100),'yy':Q(1,8)}
XVZ={'zyz':1,'yz':t}
B0={'z':1,'':t/5}
for w in ['zz','zzz','zzzz','zzzzz','zyzy','zzyy','zyzyy','zzyyy','zzzzy']:
    print(w,full(w))
eq(full('zyzy')-full('zzyy'),-282*D)
eq(full('zyzyy')-full('zzyyy'),-52*((2*u-1)*D+H))
eq(full('zyyy'),216*(r*full('zyy')/900-t*full('yyy')/900)+228*3*r*t*r)
T=tr(K,B,{'z':1})+18*tr(K,{'z':1},{'zy':1})+324*tr({'y':1,'':-r},{'yzzy':1})
T+=648*(2*tr(XVZ,S)-tr(S,S))
P=s.expand(T.subs({D:0,H:0}))
print('P =',P)
eq(T-P,(Q(1809639,125)-26406*u-17496*t*t)*D+7857*H)
cent=tr(K,B0,B0)
print('centering',cent)
print([cent.subs({u:a,t:b}) for a,b in product((Q(1,2),Q(5,9)),(Q(1,5),s.sqrt(Q(1,3))))])
def bern(polyvar,x,ab,y,cd):
    # Homogenize via projective coordinates. Divide each coefficient by its binomial factors.
    a,b=ab;c,d=cd
    p=s.Poly(polyvar,x,y)
    m,n=p.degree_list()
    A,B=s.symbols('A B')
    transformed=sum(v*(a+b*A)**i*(1+A)**(m-i)*(c+d*B)**j*(1+B)**(n-j) for (i,j),v in p.terms())
    f=s.Poly(transformed,A,B)
    coeffs=[(f.nth(i,j)/(s.binomial(m,i)*s.binomial(n,j)),(i,j)) for i in range(m+1) for j in range(n+1)]
    print('bernstein',ab,cd,m,n,min(coeffs))
    assert min(coeffs)[0]>0
a,b=Q(1,2),Q(5,9)
bern(P-88-12500*t*t,u,(a,b),t,(0,Q(1,5)))
gap=85+11000*t*t+1400*(L-b)**2-(Q(3,4)+t)**2*(Q(250,9)+(L+b)*(18*L-5)**2)
c=Q(9,4)
for lo,hi in [(b,(b+c)/2),((b+c)/2,c)]:
    bern(gap,L,(lo,hi),t,(0,Q(1,5)))
for a in [Q(1,2),Q(51,100)]:
    masses=[Q(5687987,50),Q(153643,6),Q(4313632,75)]
    nodes=[0,Q(1,5),Q(1,4)]
    mm=[s.sympify(full('z'*i)).subs({u:a,t:0})-a**(i//2)*(1+(-1)**i) for i in range(6)]
    assert Q(1,25)<mm[4]/mm[2]<Q(1,16)<a/3
    if a==Q(51,100):
        for i,q in enumerate(mm):
            eq(q,sum(m*x**i for m,x in zip(masses,nodes))*(1+(-1)**i)*Q(1,2))
# Stronger endpoint, without Bernstein.
hi=Q(14,25); lo=Q(1,2); vmax=Q(1,25)
v,w=s.symbols('v w')
Pv=P.coeff(t,0)+v*(P.coeff(t,2)-12500)+v**2*P.coeff(t,4)
centv=cent.coeff(t,0)+v*cent.coeff(t,2)+v**2*cent.coeff(t,4)
for i in (lo,hi):
    for j in (0,vmax):
        assert Pv.subs({u:i,v:j})>51
        assert Pv.diff(u,2).subs({u:i,v:j})<0
        assert Pv.diff(v,2).subs({u:i,v:j})<0
    for j in (vmax,Q(1,3)):
        assert centv.subs({u:i,v:j})>100
    assert (i-9*i*i*vmax)>=Q(41,100)
assert centv.diff(v,2)<0 and centv.diff(u,2)==0
assert (Q(9,4)-Q(1,3))**2>16*(hi-Q(1,3))
assert 2*(hi+Q(9,4))*Q(133,100)**2<100
assert Q(1809639,125)-26406*hi>-311 and (hi-Q(1,3))*Q(22,5)<1
for j in (0,vmax):
    assert (311+17500*j)**2<35200*(3+700*j)
assert 5857*Q(41,200)>1200
p=s.expand(2*hi*(18*hi-5)**2+(2*hi+w)*(18*(hi+w)-5)**2)
print('upper bracket',p)
assert p.coeff(w,0)<58 and p.coeff(w,1)<231 and p.coeff(w,2)+(Q(9,4)-hi)*p.coeff(w,3)<1096
for left,right in [(0,vmax),(vmax,Q(1,10)),(Q(1,10),Q(1,5))]:
    z0=(Q(3,4)+right)**2
    assert 1200>1096*z0
    diff=48+11800*left**2-58*z0-(231*z0)**2/(4*(1200-1096*z0))
    print('14/25 interval gap',left,right,diff,float(diff))
    assert diff>0
