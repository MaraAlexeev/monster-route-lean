# SPDX-License-Identifier: Apache-2.0
"""Exact scalar checks for PottsCubic.md and PottsRoots.md. No VOA assumed by the code."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n, rank = 783, 57477
p, h, j = F(2, 5), F(2, 3), F(1, 15)
a = h*h/p
# Coefficients of t^2 in traces of (H + t M_d)^k, divided by binom(k,2).
m1 = 620*p
m2 = (312*p + 480*p*p)/6
m3 = (160*p + 180*p*p + 100*p**3)/10
assert (m1, m2, m3) == (248, F(168, 5), F(248, 25))
trace_s = (m3 - (j+p)*m2 + j*p*m1) / (h*(h-j)*(h-p))
assert trace_s == 8
radial = n*(a + (2-h)**2/(12-p))
assert radial == 990
cross = (n*radial - (radial + rank*trace_s/2)) / (n*(n-1))
w = a - F(8, 9)*cross
assert (cross, w) == (F(8, 9), F(26, 81))
assert n*(n-1) == 612306

# Check the second difference on a basis of (A, B', norm product, J).
for row in range(4):
    A, B, I, J = (F(k == row) for k in range(4))
    G = 2*A - h*B - 2*a*I + (a-3*w)*J
    rp = 3*(a+w)*J
    rz = 2*a*J - h*G
    rm = -h*(G-B+A) + h*G/2
    assert rp-2*rz+rm == 2*h*A - 2*a*I
    # Subtract the version with the two unbarred slots interchanged.
    swapped = 2*B - h*A - 2*a*J + (a-3*w)*I
    assert G-swapped == (2+h)*(A-B-cross*(I-J))
    assert F(9, 4)*G-(3*A-J-F(11, 3)*I) == F(3, 2)*(A-B-cross*(I-J))

eig = [3*radial-1-F(11, 3)*n, 3*trace_s/2-1, -1]
dims = [1, rank, n*n-1-rank]
assert eig == [98, 11, -1] and dims[-1] == 555611
assert sum(d*e for d, e in zip(dims, eig)) == n*98
assert sum(d*e*e for d, e in zip(dims, eig)) == n*98**2
for value, tr in zip(eig, [n, 0, 0]):
    assert value**2 == 10*value + 11 + 11*tr
assert 10*eig[0]+11+11 == 1002
assert 2*eig[0]/(n+1) == F(1, 4)
for t in (0, 1, F(100, 9)):
    assert 782*(t*t - 10*t - 22) + (98-t)**2 == (9*t-100)*(87*t+76)
assert F(100, 9) + F(782, 9) == 98
assert (F(100, 9)**2 + F(782, 81)) == 10*F(100, 9) + 22
# The second-variation and power-sum tests permit t=2.
assert 1 + 256 + 526 == n
assert 2 + 256*F(3, 8) == 98
assert 4 + 256*(F(3, 8)**2 + F(1, 128)) == 42
assert 0 < F(1, 128) < (F(1, 2) - F(3, 8))**2
print("K eigenvalues", list(map(int, eig)), "multiplicities", dims, "scalar w", w)

# For u=3 and 10/3 compare Q(2q) with rational bounds by squaring only positive sides.
t = F(9, 32)
for u, c, target in [(F(3), F(7, 40), F(147, 40)), (F(10, 3), F(5, 32), F(4))]:
    beta2 = F(1, 4) - p*c*c - 2*t*t
    lam = F(4, 9) + u*u/3
    base = 8*(2*p*c**3 + 4*c*t*t + F(4, 3)*t**3*u)
    coeff = 8*(F(3, 2)*beta2 + 6*t*t)
    assert beta2 > 0 and coeff > 0 and base < target
    diff = coeff**2*beta2*lam - (target-base)**2
    if u == 3:
        assert diff > 0 and lam == F(31, 9)
    else:
        assert diff == 0 and lam == F(112, 27) and beta2/lam == F(9, 64)**2
# Multiply the cap estimate by sqrt(6). At s=sqrt(2/3) it is affine in d.
for d in [0, 1]:
    assert 8*F(2, 3) + 2*d + F(13-3*d, 6) <= 9
assert 1-8*t*t == F(47, 128) < F(2, 3)
assert F(80, 7) < F(27, 2) < F(147, 40)**2

# Ising moments and separation of the two unordered pairs.
def negative(c):
    second = F(8, 15)*c + F(16, 15)*c*c
    line = F(16, 25)*c*c
    mass = F(256, 7)*(p*c-second+3*line)
    assert mass == F(512, 525)*c*(32*c-5)
    return mass

hi = F(1, 6)
lo = F(5, 32)
assert F(5, 8) < (1-hi)**2
assert F(9, 5)*hi*(1-hi) == F(1, 4)
assert F(81, 4)*(2*hi-F(1, 16))**2*negative(hi) == F(169, 2100) < F(1, 12)
assert negative(lo) == 0
assert F(6, 5)*lo*(1-lo) == 2*t*t
assert (F(1, 2)-2*lo)/h == F(9, 32) and F(3, 4)/h == F(9, 8)
assert F(9, 32)*h+F(9, 8) == F(21, 16)
assert (2*F(21, 16)-2)/t == F(20, 9)
assert F(1, 4) - 2*beta2 == F(11, 128) > F(1, 12)
# Compression of M_e. The antilinear part has size 1/16 off the root line.
for sq, proj, value in [(F(1, 9), 0, F(1, 8)), (F(100, 9), 1, F(11, 16))]:
    c_action = F(1, 9) + F(proj, 3) + sq/3
    assert lo*h + F(9, 64)*c_action == value
    assert value - (F(5, 8) if proj else F(1, 16)) == F(1, 16)
    assert (value - F(1, 16))**2 == (t*h)**2*sq
print("Cap at cubic value 3, exact endpoint 10/3, overlap and sign checks passed")
