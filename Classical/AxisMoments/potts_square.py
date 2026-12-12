# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic for PottsSquare.md. Run from the repository root."""
from fractions import Fraction as Q
from triangle_spectra import reduced
from triangle_potts import kac

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

h = Q(2,5)
n = 8671
# Complete the square in Norton's inequality, t = 5 lambda / 8.
assert (1+h*Q(5,8))**2-2*h*Q(5,8)**2 == Q(5,4)
assert Q(5,8)**2 * Q(16,5) == Q(5,4)

# q_± = p/10 + r c/||c|| ± k x
a, rr, kk = Q(1,10), Q(27,125), Q(9,50)
assert h*a*a+rr+kk == h
constant = 2*h*a**3 + 3*h*a*kk
slope = Q(5,4)*rr+3*kk
assert (constant,slope) == (Q(14,625), Q(81,100))
limit = (2*h-constant)/slope
lam = limit**2/rr
assert (limit,lam) == (Q(24,25),Q(64,15))
assert limit/lam == Q(9,40)
assert Q(9,40)*Q(5,4)*lam == Q(6,5) and Q(9,40)*lam == Q(24,25)
assert kk/Q(9,40) == Q(4,5)

# The strict case gives a forbidden tangent eigenvalue.
d = 128/(25*lam)
assert d == Q(6,5)
for A in (0,a):
    B = (5-2*A)*Q(1,8)
    assert (B*(1-B) - Q(16,5)*A*(1-A)/d) == (Q(15,64) if A == 0 else 0)
    assert 2*h*A+d*B == Q(3,4)+A/2
    assert (2+h)*A + (4-h)*B - 2 == Q(1,4)+Q(3,2)*A
assert not any(Q(1,4) < v < Q(2,5) for m in (3,4) for v in kac(m))

# Traces from Matsuo for two perpendicular vectors p,x with px=(2/5)x.
j,k = Q(1,15), Q(2,3)
t2 = 4620
t3 = 900*h+620*h
t4 = 332*h*h-116*2*h+228*h*h+52*h+80*h*h
assert (t3,t4) == (608,Q(152,5))
rows = reduced([[2,2,1,t2], [h,j+k,j,t3-2*h], [0,2*j*k,j*j,t4-4*h*h]])
d_E,d_S,m = [row[-1] for row in rows]
assert (d_E,d_S,m) == (690,192,2856)
stress = (2-h)**2/(12-h)
average = (n*stress+2*(d_E-h))/(n+2)
assert (stress,average,lam-stress) == (Q(32,145),Q(112,295),Q(352,87))
assert 11*average < lam
print("Threshold",lam,"mean",average,"squared operator target",lam-stress)
