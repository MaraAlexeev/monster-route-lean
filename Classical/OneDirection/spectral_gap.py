# SPDX-License-Identifier: Apache-2.0
"""Rational checks for rounding a nearly minimal stress. Python 3, no packages."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations_with_replacement
if not __debug__: raise SystemExit("Run without -O.")
grid = (0,1,8)
def C(i,x,y,z):
    p=y+z
    if i==0: return 8*(y-z)**2
    if i==1: return -(p-1)*(p-9)+(x-1)*(Q(19,2)*(p-1)-8)
    return 10*(p-8)*(p-2)+(x-8)*(16-Q(38,3)*(p-2))

def cyclic(g,d):
    x,y,z=[Q(i)+j for i,j in zip(g,d)]
    return C(g[0],x,y,z)+C(g[1],y,z,x)+C(g[2],z,x,y)
for g in combinations_with_replacement(grid,3):
    val=cyclic(g,(0,0,0))
    grad=[]
    for i in range(3):
        a=[int(k==i) for k in range(3)]
        grad.append((cyclic(g,a)-cyclic(g,[-v for v in a]))/2)
    # The only linear losses on a central zero triple have to be excluded.
    if val:
        assert val-sum(abs(w)*(Q(8,10000) if j==0 else Q(1,25))
                       for w,j in zip(grad,g))>=6
    else:
        assert g in [(0,0,0),(0,1,1),(0,8,8),(1,1,8)]
        assert all(v>=0 for v in grad)
    if not val:assert all(not w for j,w in zip(g,grad) if j)


def moments(c):
    u=c*(24-c)/48
    t=c/12
    a=2-2*t
    m=[196883,0,Q(13858,3)*u,899*a*u,Q(644,3)*a*a*u+Q(2050,9)*u*u,
       Q(175,3)*a**3*u+Q(1075,9)*a*u*u]
    return [16**j*(sum(comb(j,k)*t**(j-k)*m[k] for k in range(j+1))-(a+t)**j) for j in range(6)]

def fsum(c,i,x):
    u=c*(24-c)/48
    t=c/12
    a=2-2*t
    v=x/16-t
    m=Q(13858,3)
    n=899*v
    s=(496*a*v+148*v*v)/3+965*u/9
    r=992*v*v/3-116*a*v+40*u/3
    l=32*(n+t*m)
    l2=512*(s+r+4*t*n+2*t*t*m)
    if i==0:d=8*512*(s-r)
    if i==1:d=-l2+10*l-9*m+(x-1)*(Q(19,2)*(l-m)-8*m)
    if i==8:d=10*(l2-10*l+16*m)+(x-8)*(16*m-Q(38,3)*(l-2*m))
    return d*u-2*v*v*C(i,x,16*(a+t),x)

def interp(fun,n):
    # power coefficients by forward differences at 0,...,n
    p=[Q(0)]*(n+1)
    values=[fun(Q(j)) for j in range(n+2)]
    accum=[Q(1)]
    for k in range(n+1):
        for j,v in enumerate(accum):p[j]+=v*values[0]
        values=[b-a for a,b in zip(values,values[1:])]
        accum=[(v-k*w)/(k+1) for v,w in zip([Q(0)]+accum,accum+[Q(0)])]
    assert not values[0]
    return p
c0=Q(1,2)
h=Q(1,10**9)
def mag(poly,r):
    return sum(abs(x)*r**i for i,x in enumerate(poly))

def quotient(fun,n):
    return mag(interp(lambda d:fun(c0+d),n)[1:],h)
def trace(f,n):
    p=interp(f,n)
    return lambda c:sum(z*w for z,w in zip(moments(c),p))
m=trace(lambda x:x*(x-1)**2*(x-8)**2,5)
def D1(x):return x*(x-1)*(x-8)**2/49
def D8(x):return x*(x-8)*(x-1)**2/392
def W(x):return x*(x-8)**2/49-Q(5,7)*D1(x)
r=Q(1,25)
def alpha(i):
    return interp(lambda d:fsum(c0,i,i+d),4)[1]
def poly(x):
    return alpha(1)*D1(x)+alpha(8)*D8(x)
# Every quotient bound concerns (F(c0+e)-F(c0))/e. Degrees follow directly
# by counting powers in the displayed moments (≤5) and slice formulas (≤4).
D=lambda x:x*(x-1)**2*(x-8)**2
budget=Q(44,1000)
assert not m(c0) and quotient(m,6)*h<budget
assert all(D(Q(i)+r*sign)>budget for i in grid for sign in (-1,1) if i or sign>0)
assert (1-r)**2*(8-r)**2>55
assert (1-r)*(7-r)**2>40 and (8-r)*(7-r)**2>40
Z0=budget/55
V=budget/40
assert Z0==Q(8,10000) and V==Q(11,10000)
assert trace(W,4)(c0)==96256 and quotient(trace(W,4),6)*h<Q(1,1000)
assert trace(poly,4)(c0)==0 and quotient(trace(poly,4),6)*h<Q(32,100)
for i in grid:
    w=interp(lambda d:W(i+d),4)
    assert w[0]==int(i==1)
    if i: assert not w[1] and mag(w[2:],r)<2
    else: assert mag(w[1:],r)<3
    T=lambda c:interp(lambda d:fsum(c,i,i+d)-poly(i+d),4)
    p=T(c0)
    assert not p[0] and abs(p[1])<=33000*int(i==0) and mag(p[2:],r)<5100
    assert sum(quotient(lambda c:T(c)[j],8)*r**j for j in range(5))<30000
assert 3*Z0+2*V+Q(1,1000)<Q(1,2)
assert 4+4*Q(19,3)<30
U=Q(32,100)+196882*30000*h+33000*Z0+5100*V
assert U<39
assert (3*39/Q(24,100)+90*Q(13858,3)*V)/6<160<Q(62868,131)
c=c0+h
assert Q(13858,3)*c*(24-c)/48<34**2
overlap=Q(564,48)*(Q(96,1600)-c/12-Q(313,1000)*34/96256)
assert overlap>Q(214,1000) and overlap+c0/96>Q(219,1000)
assert c/2+Q(1,4)-2*Q(219,1000)<Q(1,16)
print("Charge gap: cluster radii, rank, cyclic weights, interpolation bounds, odd error and final distance passed.")
