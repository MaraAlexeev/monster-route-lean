# SPDX-License-Identifier: Apache-2.0
"""Exact numerical bounds in StrictNorton.md."""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

d = 196883
A = F(13858, 3)
sizes = (258, 361)
assert sum(n**2-1 for n in sizes) == d
assert d+1 == 6*32814
assert F(d+1, 3) == 4620+12*5084
assert A+F(2, 3) == 4620

for n in sizes:
    s2 = 2*n*A/(n*n-4)
    assert s2*(F(n, 2)-F(2, n)) == A
    margin = F(1, 3)-s2/n
    assert s2/n < F(7, 50) and margin > F(19, 100)
    assert s2 < 36 and s2*(F(1, 2)+F(1, n)) < 19
    third = s2*(F(n, 4)-F(3, n))
    assert third == A*(n*n-12)/(2*(n*n-4)) != 899
    assert s2*(n-2)**2/(n*(n-1)) > 25
    print("Matrix size", n, "exterior-square margin", margin, "third trace", third)

assert A-2*19-40 > 3*1500
assert d+2-A/10 > 3*65000
assert 9*(F(36, 1500)+F(1, 65000)) < 1
assert comb(d, 2) > 21493760
print("Exterior-square rank", comb(d, 2), "weight-three space", 21493760)
