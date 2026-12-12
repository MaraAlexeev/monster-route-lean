# SPDX-License-Identifier: Apache-2.0
"""Exact scalar checks for RootLaw, RootExtraction and PottsRotations.

The diagram calculation is separate in root_graphs.py. No large matrices
are constructed here. All scalar calculations use rational arithmetic.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n = 783
N = n*(n+1)//2
assert (N, 3*N) == (306936, 920808)
# On W, M^dagger M has eigenvalues 0 and 98, the latter on n dimensions.
for m in (0, 98):
    assert (72+36*m)*(1-F(m, 100)) == 72
assert 72*N+36*98*n == 81*N
assert (81-900//100) == 72
assert 36*(1+n+98) == 9*3528
# K, J on the scalar line and on the two traceless summands.
for k, j in ((98, n), (11, 0), (-1, 0)):
    assert k*k == 10*k+11+11*j
    q = (11+F(j, 9)-k)/12
    assert q*q == q
    f = 36*(1+j+k)
    assert q*f == 0 and k*f == 11*f + 3528*j

# For a root, K(P)=11P+I, tr P=9. The root map is an involution.
assert 11-2*10+9 == 0
s = F(1, 3)
assert s*s-(10*s)*s == -1
# The two products of distinct rays have norm squared 9 or 20.
assert (9+11*0, 9+11*1) == (9, 20)
neighbors = 9*3528 - 9**2
common = 36*(81+9)
assert neighbors == 31671 and neighbors < N-1
assert common == 3240 and common//3 > n
assert 2*n == 1566 and 81*(F(2*n+1, n)-1) > 81

# Direct Ising argument. p, E and Z use the notation in PottsRotations.md.
a, b, d = F(5, 32), F(9, 64), F(9, 32)
p, h = F(2, 5), F(2, 3)
gram_c = (F(20, 81)+F(1, 81)+F(11, 3))/3 - h*h/p
assert gram_c == F(16, 81)
assert p*a == F(1, 16)
assert p*a*a + b*b*gram_c + 2*d*d/9 == F(1, 32)
assert 2*p*a*a + h*2*d*d/9 == F(1, 32)
assert 2*p*a-4*F(1, 32) == 0
f_line = F(1, 16)/(12-p)
tr1 = n*F(10, 87)/4
tr2 = 4*(F(1, 4)-f_line)+n*F(10, 87)**2/16
assert (f_line, tr1, tr2) == (F(5, 928), F(45, 2), F(13, 8))
half = (tr2-tr1/16)/(F(1, 2)**2-F(1, 32))
small = 16*(tr1-half/2)
assert (n-small-half, small, half) == (430, 352, 1)
upper = b/16
assert upper == F(9, 1024) and F(1, 4)-8*upper > F(1, 12)
print(f"{N} rays, {3*N} roots, {neighbors} neighbors, {common} common neighbors")
print("Ising multiplicities", int(n-small-half), int(small), int(half))
print("Upper overlap before the second Ising sign:", upper)
