# SPDX-License-Identifier: Apache-2.0
"""Exact coefficient checks for RankIdentity.md, independent of a model."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# q*j = E4^3 times the reciprocal of the Euler product to power 24.
def mul(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(5)]


e4 = [1]+[240*sum(i**3 for i in range(1, j+1) if j % i == 0) for j in range(1, 5)]
qj = mul(e4, mul(e4, e4))
for k in range(1, 5):
    qj = mul(qj, [comb(23+j//k, 23) if j % k == 0 else 0 for j in range(5)])
assert qj == [1, 744, 196884, 21493760, 864299970]
d, A = 196883, F(13858, 3)
r3 = 21493760-d-1
r4 = 864299970-2-2*d-r3
assert (r3, r4) == (21296876, 842609326)
skew, sym = comb(d, 2), comb(d+1, 2)
t = sym-d-1
alpha = F(45, 169)
assert F(d+1, 6) == 32814
assert A+F(2, 3) == 4620 and F(d+1, 3) == 4620+12*5084

# delta is the trace of the compressed K on F(P), minus 899d.
# Before subtracting the nonnegative block errors all functions are affine.
for delta in (0, 1, -1):
    mixed = 899*d+delta
    skew_k = -d*A/2
    skew_k2 = (d*A*A-A*mixed)/2
    tr_r = skew_k+F(skew, 3)
    tr_r2 = skew_k2+F(2, 3)*skew_k+F(skew, 9)
    assert tr_r == 282*r3
    assert tr_r2 == 282**2*r3-A*delta/2
    t_k = d*A/2-A-mixed
    t_k2 = (d*A*A+A*mixed)/2-A*A-899**2*d-2*899*delta
    tr_g = t_k+F(7, 3)*t
    tr_g2 = t_k2+F(14, 3)*t_k+F(49, 9)*t
    assert tr_g == 54*r4-delta
    assert tr_g2 == 54**2*r4+507*delta
    assert alpha*(tr_r2-282*tr_r)+tr_g2-108*tr_g+54**2*r4 == 0
assert alpha*A/2 == 615
assert alpha*F(282**2, 54**2) == F(11045, 1521)
print("Target ranks", r3, r4, "weight ratio", alpha*F(282**2, 54**2))

# The two equations for K² agree with the fourth trace on every block.
a, b, m, n = F(496, 3), -116, F(965, 9), F(40, 3)
for x in (F(-1, 3), F(845, 3)):
    assert x*x == (a-b)*x+m-n
for x in (F(-7, 3), F(155, 3)):
    assert x*x == (a+b)*x+m+n
assert 899**2 == (a+b)*899+m+n+a*A
assert A*A == (a+b)*A+m+n+m*d
assert 3*F(155, 3) < 899 and 2*F(845, 3) < A
print("The third and fourth trace coefficients agree on all blocks")
