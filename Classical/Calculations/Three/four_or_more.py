# SPDX-License-Identifier: Apache-2.0
"""Check the strict upper bound for at least four interior energies.
Run in the same directory as three_levels.py. Its assertions run first.
"""
import sympy as sp
from three_levels import A, B, D, G, H, J, L, a, c, h, k, q, s, tr7

alpha = -G.nth(6)
assert sp.expand(alpha-7*c/24-sp.Rational(7,2)) == 0
s7_minus = tr7-sum(s[i]*G.nth(i) for i in range(6))-(k-1)*G.nth(0)+3*a**7/4
def integral(p):
    v = sp.Poly(p,h)
    assert v.degree() <= 7 and sp.expand(v.nth(6)+alpha*v.nth(7)) == 0
    return sp.expand(sum(s[i]*v.nth(i) for i in range(6))+s7_minus*v.nth(7))
basis = [1,h,h**3+(1-alpha)*h**2/2]
N = sp.Matrix(3,3,lambda i,j: integral((1-h)*basis[i]*basis[j]))
det = sp.expand(N.det())
R = sp.expand((alpha-1)*D+2*q[2])
U = 5*c**7+288*c**6-1606*c**5-98400*c**4+249368*c**3+3612576*c**2+1105536*c+1248768
V = 155*c**4+5696*c**3+30172*c**2+13660*c+4848
W = 155*c**4+1577*c**3-107234*c**2+682300*c-15408
positive = (c**2*(60-c)*(24-c)**2*(12-c)*(2*c-1)*(142-5*c)
            *(5*c+22)**2*(7*c+68)*W)
assert sp.expand(48*U*R-36864*V*det-positive) == 0
upper = sp.Rational(26,5)
assert 3612576 > 1606*upper**3+98400*upper**2
assert 682300-107234*upper > 2*15408

# Verify the residual evaluation by polynomial division, with no assumptions
# on the sixth moment. The first script checked the recurrence factorization.
s6 = sp.Symbol("s6")
moments = s+[s6,alpha*s6+s7_minus]
qpoly = D*h**3+sum(q[i]*h**i for i in range(3))
weighted = sp.Poly(((alpha*D+2*q[2])-D*h)*qpoly**2,h)
res = sum(weighted.nth(i)*moments[i] for i in range(8))
assert sp.expand(6144*res-D*J*L*(A*k+B)) == 0
for x,cap in [(sp.Rational(4,5),57478),(2,11911),(sp.Rational(26,5),987)]:
    assert (-B/A).subs(c,x) == cap
print("Gram determinant, signs, strict bound and sample values verified.")
