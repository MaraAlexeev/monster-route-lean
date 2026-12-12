# SPDX-License-Identifier: Apache-2.0
"""Arithmetic in PeakIdeal.md. Run as python3 -B peak_ideal.py."""
from fractions import Fraction as F
from math import comb

from baby_moments import n, N, lam, mu

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

v = F(9, 47)
assert v+(32-v)*(lam-v)/(837-v) == mu
assert lam == 6+mu and 3*mu < lam
assert (837-6)/mu == 1939
assert 1+(837-lam)**2/(38*lam+153-lam**2) == 1939

L = F(3, 2)
for s in [F(7, 10), F(1), F(5, 3), F(47, 2)]:
    m1, m2, m3 = 279*s, 19*s+17*s*s, 5*s+3*s*s+s**3
    assert L*m1-m2 == 17*s*(F(47, 2)-s)
    assert L*m2-m3 == s*(F(47, 2)-s)*(1+s)
assert (279+289*F(45, 4))/L == F(4707, 2)
assert -10+289/F(49, 2) > 0
assert 279*F(47, 2) == n*L
cubics = comb(n+2, 3)-N
assert cubics == 356058746
lower = comb(n+3, 4)-n*cubics
assert lower == 13673950252485 > 1000*N
print("Possible multiplication ranks: 1939 or at least 2354")
print("Degree-four lower bound", lower)
print("Stabilization cutoff", 2*(n-1)+3)
