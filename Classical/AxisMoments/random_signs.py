# SPDX-License-Identifier: Apache-2.0
"""Exact numerical checks for the Grassmannian obstruction in RandomSigns.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

d = 196_883
A = Q(13_858, 3)
N = A * d
a = Q(1, 40)
lam = 6 * (d + 2)
L = 8 * (3 * A + 2) / N
h = 4_500_000_000
for rank in (98_304, 96_256):
    t = Q(d - 2*rank, d)
    assert 6*d*abs(t) + 12*abs(t) + 12 <= lam*a
assert lam*(1-a)/(L*(1+a)) >= 2*h
assert 4*h < 2**35
M = d*(d+1)//2
assert M < 2*10**10
assert 3*(1+Q(M, 10**8)) < 2**10
assert 3*(1+Q(M, 10**9)) < 2**6
assert M + 10**10 < 3*10**10
assert M + 24*10**9 < 44*10**9
assert 5*Q(6, 5)**6 < 16
assert M + 10**11 < 12*10**10

# Columns: degree, theta, log2 dimension bound, upper bound on bracket,
#          number of factors per block, bits saved per block.
rows = [
    (10**8, Q(1, 2), 10**9, Q(4, 5), 4, 1),
    (10**9, Q(9, 10), 6*10**9, Q(1, 5), 1, 2),
    (10**10, Q(999, 1000), 3*10**10, Q(1, 2**8), 1, 8),
    (24*10**9, Q(2499, 2500), 44*10**9, Q(1, 2**10), 1, 10),
    (10**11, 1-Q(3, 2_000_000), 8*10**10, Q(1, 2**18), 1, 18),
]
for degree, theta, logm, bound, block, bits in rows:
    assert 0 < 1-((theta-a)/(1-a))**2 < bound
    assert bound**block <= Q(1, 2**bits)
    slack = ((h-1)//block)*bits - logm - 35
    assert slack > 10**8
    print(f'D={degree}, theta={theta}, 2*dimension*tail < 2^(-{slack})')
assert N*(1-rows[-1][1])/2 > 682 > 480 > Q(62868, 131)
assert N*(1-rows[-2][1])/2 > 181_893 > 138_580
