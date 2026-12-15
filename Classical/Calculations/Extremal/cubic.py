# SPDX-License-Identifier: Apache-2.0
"""Exact moment calculation for Cubic.md. Requires SymPy."""
from sympy import factor, symbols

d = symbols("d")
a = (5*d-497)/213
b = (40*d-24353)/8733
m = d*(d-1)/2
n = m-1
s1, s2 = -d*a/2, d*a*(a-b)/2
t1, t2 = d*a/2-a-d*b, d*a*(a+b)/2-a*a-d*b*b
r1 = s1 + m/3
r2 = s2 + 2*s1/3 + m/9
g1 = t1 + 7*n/3
g2 = t2 + 14*t1/3 + 49*n/9
cube = d*a*b*b-a**3-d*b**3
q = cube + s2 + s1/3 + m/27 + 7*t2 + 49*t1/3 + 343*n/27
gap = factor(q-r2**2/r1-g2**2/g1)
print("traces", factor(r1), factor(g1))
print("third moment excess", gap)
assert factor(gap+5*d*(d-196883)*(5*d-497)*(5*d+77)*(11*d+71)/
              (601648391*(1139*d+419)))==0
assert (r2/r1).subs(d,196883)==282 and (g2/g1).subs(d,196883)==54
