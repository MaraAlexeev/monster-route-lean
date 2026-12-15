# SPDX-License-Identifier: Apache-2.0
"""Rational checks for the stress strata and fifth transport, using the standard library."""
from fractions import Fraction as F
from collections import defaultdict

# Compare tr(Lx^2 Ly [La,Lb]) with two exterior Gram terms on primary inputs.
# Tree monomials nested by middle label and lexicographic order of terminal pairs.
form = defaultdict(F)
def pair(*letters):
    return ''.join(sorted(letters))
def tree(a,b,c,d,e,s):
    form[c,tuple(sorted((pair(a,b),pair(d,e))))] += s
def metric(a,b,c,d,e,s):
    form[pair(a,b),pair(c,d,e)] += s
for w,s in [('xxyab',1),('xxyba',-1)]:
    for i in range(5):
        a,b,c,d,e=w[i:]+w[:i]
        tree(a,b,c,d,e,30*s)
        tree(a,d,c,b,e,4*s)
        tree(a,e,c,b,d,-22*s)
        metric(a,b,c,d,e,F(62,3)*s)
        metric(a,c,b,d,e,F(10,3)*s)
# Subtract 52 (W(xy,x;a,b) - W(xx,y;a,b)).
for w,s in [('xyx',-52),('xxy',52)]:
    x,y,z=w
    for (a,b),t in [('ab',s),('ba',-s)]:
        tree(x,y,a,z,b,t)
        metric(z,b,x,y,a,F(t,3))
assert all(v==0 for v in form.values())
print("Transport passed.")

d=196883
A=F(13858,3)
def G(c):
    c=F(c)
    return 1+(2*c-1)*(5*c+22)*(7*c+68)/(2*(c*c-55*c+748))
assert G(F(47,2))==96256 and G(3)<16 and G(21)<16465
assert F(65**2,2*34**2)>F(9,5)
def Z(p,k):
    return A+F(14,3)-2*(A+F(7,3))*k/d-2*(899+F(7,3))*k*p**2/(3*A*(1-p**2))
def K(p):
    return Z(p,0)/(Z(p,0)-Z(p,1))
for a,b,ka,gb in [(F(1,8),F(1,4),94343,1646),(F(1,4),F(1,2),83135,4639),(F(1,2),F(3,4),51203,16465)]:
    assert K(a)<ka and G(12+12*b)<gb and ka+gb < 96246
assert G(F(27,2))<1009 and G(23)<58826 and 96247-1008>=95230
def variance(r):
    return (2050-F(13858**2,r), 60048-F(2*13858*183025,r), 134785-F(183025**2,r))
k=95850
r=d-k
assert Z(F(0),k)==124 and 124*A/(2*k)<3
assert F(13858,r)<F(138,1000) and F(183025,r)<F(182,100)
a,b,c=variance(r)
assert a<150 and b<10000 and c<0
assert 22**2>450 and 2*22*700>30000
assert 124*F(138,1000)+22<40 and 124*F(182,100)+700<2880
r=d-95230
a,b,c=variance(r)
assert c<0 and b+c/32>0 and a+b/64+c/4096<275
assert (13858+F(183025,64))/r<F(1,6)
assert 95849+1+275*F(36,25)<96256
print("Stratum estimates passed.")
