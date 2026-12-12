# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for PartialSymmetry.md and ApproximateSign.md."""
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

from fractions import Fraction as F
d, A = 196883, F(13858,3)
B, beta, t, c = F(155,13858), 899/A, F(4,5), F(9,5)
U, V = 1+3*(beta-B), 2*(beta-3*B)
for r,M0,p,delta in [(16,60,F(102,1000),F(1,10)), (216,4,F(94,1000),F(0))]:
    assert A*A*p*p >= (F(644,3)*r+F(2050,9))*M0
    l = 1+2*r/A+delta/6
    k,P,Q = 3*(2*t-l*t*t),4*(3*t-l*t*t),8*t*t
    D = p*(P*(beta-B)+Q*(beta*beta-B*B))
    E = V-(P*(1-B)+Q*(1-B*B))*M0/d-D/(2*c)
    W = U+P*B+Q*B*B+c*D/2
    assert k>0 and P>0 and E>0 and 4*k*E-W*W>F(1,200)
    print("r, M0, delta, 4kE-W^2:", r, M0, delta, 4*k*E-W*W)

rho = F(93,169)
assert rho == 3*(899-F(155,3))/A
assert rho*A/6 < 424 and 96*rho+32 < 85 and 96+32*rho < 114
assert F(85+2*114,3) < 105
assert 424+105*3 < 744 < 424+105*4
assert A > 32*3
assert 216**2 > F(644,3)*216+F(2050,9)
assert 60*A/2 == 138580 and 60*2*A == 554320
assert F(15,100000) < 138580/(A*d) < F(16,100000)
assert 60/F(1,10) == 600
assert 98_304-600 > 96_256 and 196884-2*98304 == 276
print("Specified map through codimension 3. Sign tolerance", 60*A/2, "with rank change at most 600.")
