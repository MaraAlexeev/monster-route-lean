# SPDX-License-Identifier: Apache-2.0
"""Exact polynomial checks for the unrestricted second eigenvalue proof.
Python 3 and SymPy. All computations are rational."""
import sympy as S
from itertools import product
from math import comb
from fractions import Fraction as F
def traces(u,t):
    f=3*u*t
    # z=x−tj, y0=x²−j/3, v=z*z=y0−2tz
    n=1-3*t*t; m=f-3*t+6*t**3; r=u-F(1,3); b=f-t
    k=r-4*t*b+4*t*t*n
    l=r-2*t*b
    # z*y0=r*z−t*y0; (z*y0,z)=l; (z*y0,y0)=r*b−t*r
    w=r*r*n-2*t*r*b+t*t*r
    h=r*b-t*r
    # q=(y0²,y0) ≥ u²−r−1/9
    q=u**2-r-F(1,9)
    # Z=L_z, V=L_y0; C2=Tr Z² etc
    C2=4620*n; C3=900*m; C4=216*k+228*n*n
    D2=900*l;D3=216*(h-2*t*l)+228*n*b
    D4=12*(q-4*t*h+4*t*t*l)+48*(w-2*t*(h-2*t*l))+24*(2*b*m+3*n*l)
    E2=166*(q-2*t*h)+50*w+F(322,3)*n*r+F(362,3)*b*b
    # M = Y + 2 X², Y=V+I/3, X=Z+tI
    j=F(1,3)+2*t*t
    S=D2+2*C4+4*t*C3+j*C2
    return S-u*C2,D2,D3,D4,E2

def mixed(u,t,c):
    A,D2,D3,D4,E2=traces(u,t)
    f=3*u*t; n=1-3*t*t; r=u-F(1,3); b=f-t
    l=r-2*t*b; h=r*b-t*r
    q=r*(r-F(1,3))
    aa=r*(r-F(1,3))**2
    J=38*aa+F(164,3)*b*h-144*h*r*t-2*l*r*r+F(134,3)*l*r+F(62,3)*n*q+24*q*r+98*q*t*t
    mix=E2+2*D4+4*t*D3+(2*t*t-r)*D2
    total=A+2*c*mix+c*c*(J-r*E2)
    dc=380*c+c*c*(76*(r-F(1,3))+F(62,3)*n+24*r+98*t*t-166*r)
    return total,dc

R=S.Rational
u,t,l=S.symbols('u t l')
T,C = map(S.expand, mixed(u,t,6))
assert T == S.expand(t**4*(21600-86400*u)+t**2*(15552*u**3+54432*u**2-15876*u-300)-5616*u**3-1872*u**2+1992*u+208)
assert C==1296*t*t-2376*u+2904
def bernstein(pol,vars,bounds,depth=0):
    if depth>9:raise ValueError(bounds)
    p=S.Poly(pol.subs({z:a+(b-a)*z for z,(a,b) in zip(vars,bounds)}),*vars)
    deg=p.degree_list()
    co=dict(p.terms())
    for j,d in enumerate(deg):
        out={}
        for key,v in co.items():
            k=key[j]
            for i in range(k,d+1):
                new=key[:j]+(i,)+key[j+1:]
                out[new]=out.get(new,0)+v*R(comb(i,k),comb(d,k))
        co=out
    if len(co)==S.prod(d+1 for d in deg) and min(co.values())>0:
        return 1
    axis=depth%len(vars)
    a,b=bounds[axis]
    c=(a+b)/2
    return sum(bernstein(pol,vars,bounds[:axis]+[sub]+bounds[axis+1:],depth+1) for sub in [(a,c),(c,b)])
def prove(U,H,J):
    # hessian rank excludes t>=1/5 by primary test
    basic=1552-3288*u+(14076*u-3660)*t-7200*t*t+R(2,5)*t*(19260*u+8460-44640*t)+R(1,25)*t*(74868-196884*u+366048*t)
    for val in [R(1,3),U]:
        for w in [R(1,25),R(1,3)]:
            assert basic.subs({u:val,t:w})>2*(U+J)*(H+R(58,100))**2
    assert H**2>U and J>=4*H and U<1
    assert 2904-2376*U>0
    up=(H+t)**2*(2*u*(6*u-1)**2+(u+l)*(6*l-1)**2)
    lower=2*l**2*(T-up)+C*(u-9*u*u*t*t)*(l-u)**3
    boxes=bernstein(S.expand(lower),(u,t,l),[(R(1,3),U),(0,R(1,5)),(R(1,3),J)])
    assert boxes==7
    # Independent check of the shorter estimates in Half.md.
    for v in (R(1,3), U):
        for b in (0,R(1,5)):
            assert T.subs({u:v,t:b})-6400*b*b>=34
        assert ((2904-2376*v)*v*(1-9*v/25)/2)>=309
    D=4+(l+R(1,2))*(6*l-1)**2
    assert D.subs(l,J)<864 and H**2/(1-R(864,6400))<R(59,100)
    a=S.Symbol("a")
    E=((34-R(59,100)*D)*l*l+309*(l-U)**3).subs(l,U+a)
    assert S.expand(100*E)==S.expand(732+2515*a+391*a*a+a**3*(25177-5664*a-2124*a*a))
    assert 25177-5664*(J-U)-2124*(J-U)**2>200
    print('success', U, 'boxes',boxes, 'elementary estimates passed')
if __name__=='__main__':
    prove(R(1,2),R(71,100),R(284,100))
