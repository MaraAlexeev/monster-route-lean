# SPDX-License-Identifier: Apache-2.0
"""Rational checks for Relations.md. Run with Python 3 and assertions enabled."""
from fractions import Fraction as F

n, b = 196883, 21296876
m = n*(n-1)//2
assert n*61008 == 564*b
A = F(13858,3)
rows = ((899,A,3720,F(413540,2209)),(F(155,3),0,-52,F(4255598,19881)),(-F(7,3),0,2,F(91450,423)))
for j, mu, g, value in rows:
    s = F(61008+g,282)-(2870*(j+F(1,3))+166*mu+17960)/282**2
    assert s == value and s > 187
# Traceless row test extended to C=I. The scalar compression loses no norm.
assert 2870*(A+F(1,3))+166*F(n,3)+52*n+17960 == 282*2*61008
assert F(400882196,3713329)>107
# Endpoint tests via elementary Taylor bounds.
def exp_upper(z):
    assert 0<z<1
    return 1+z+z*z/2/(1-z/3)
def one_minus_exp_negative_lower(z):
    return z-z*z/2+z**3/6-z**4/24
h=F('.053')
assert (one_minus_exp_negative_lower(4*h)*187)**2 > 4*312
assert 12*exp_upper(2*h)<F('13.36')
assert 187>151*exp_upper(4*h)
assert 12+2*F('13.36')*F('14.36')/(4*151) < F('12.64')
r2=F(251472,131)
assert F(228231289,7336089)*r2/A*(1-r2/(4*A*n))>F('12.92')
assert r2*F(355,113)**2/(78**2*8)<F('.625')**2
assert h*exp_upper(h)<F('.056')
assert F('.681')/(1-F('.681')/443)<F('.7')
assert ((F('10.34')-F('.50'))/F('2.35'))**2>17 and F('10.34')**2 <107
assert 108*(2*n-109)//2-1 == 21257477 < b
assert 6527*6526//2 == 21297601 > b
assert min(b*(F(m,3)-b),b*(n-2))> n*n
print("All rational variation, distance and incidence bounds passed.")
