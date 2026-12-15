# SPDX-License-Identifier: Apache-2.0
"""Endpoint bounds, multiplicity elimination and sign checks. Run with sympy."""
import sympy as S
c,h=S.symbols('c h')
R=S.Rational
a=2-c/6
t=c/12
n=c*(24-c)/48
M=[196883,0,R(13858,3)*n,899*a*n,R(644,3)*a*a*n+R(2050,9)*n*n,
   R(175,3)*a**3*n+R(1075,9)*a*n*n]
T=[S.expand(sum(S.binomial(i,j)*t**(i-j)*M[j] for j in range(i+1))-(a+t)**i) for i in range(6)]
def tr(poly):
    return S.factor(sum(coeff*T[k] for k,coeff in enumerate(reversed(S.Poly(poly,h).all_coeffs()))))
def N(x):return (2*x-1)*(5*x+22)*(7*x+68)
def D(x):return 2*(x*x-55*x+748)
def f(x):return S.cancel(S.sympify(N(x))/D(x))
Q=h*h-(c+4)*h/8+(c*c+7*c+4)/248
assert S.expand(Q.subs({c:24-c,h:2-h},simultaneous=True)-Q)==0
assert tr(h*(2-h)*Q)==tr(h*h*(2-h)*Q)==0
assert S.factor(tr(h*Q*Q)/(2*Q.subs(h,2)**2)-f(c))==0
assert S.factor(tr((2-h)*Q*Q)/(2*Q.subs(h,0)**2)-f(24-c))==0
J=S.factor(tr(h*(2-h))*tr(h**3*(2-h))-tr(h**2*(2-h))**2)
assert S.factor(J+R(31,2)*c*c*(c-24)**2*(5*c-142)*(5*c+22))==0
print('Weighted Hankel determinant',J)
print('Endpoint square bounds passed.')
# f increases since 2x−1,5x+22,7x+68 increase and the positive D decreases.
assert f(12)==R(17917,29) and 617<f(12)<618
hits=[]
for k in range(618):
    P=S.Poly(N(c)-k*D(c),c,domain=S.ZZ)
    for factor,mul in P.factor_list()[1]:
        # Use QQ for polynomial remainders
        u=S.Poly(N(24-c),c,domain=S.QQ).rem(factor)
        v=S.Poly(D(24-c),c,domain=S.QQ).rem(factor)
        if v.is_zero:
            assert not factor.count_roots(R(1,2),12)
            continue
        ratio=u.LC()/v.LC()
        if not ratio.is_integer or u!=v.mul_ground(ratio):
            continue
        if factor.count_roots(R(1,2),12):
            hits.append((k,int(ratio),factor.monic().as_expr()))
assert hits==[(0,96255,c-R(1,2)),(155,2295,c-8)]
print('Integer survivors',hits)
for charge, row in [(R(1,2),{0:96255,R(1,16):96256,R(1,2):4371}),
                    (8,{0:2295,R(1,2):126976,1:67456,2:155})]:
    print('charge',charge,'quadratic',S.factor(Q.subs(c,charge)),'transverse counts',row)
    for k in range(6):
        assert S.expand(T[k].subs(c,charge)-sum(w*x**k for x,w in row.items()))==0
print('All six moments matched in both cases.')
