# SPDX-License-Identifier: Apache-2.0
"""Rational inequalities for Separation.md. All arithmetic exact."""
from fractions import Fraction as F
n=196883
r=842609326
A=F(13858,3)
q=(A+1798)/(3*A)
c=F(8,41)*A
assert (1-q)*60*(2-F(60,n)) > 64
for t in (899-F(155,3),899+F(7,3)):
    d=(A*A/2+c*c+(A/2-2*c)*t)/54**2
    l=A*(A-t)/(2*282**2)
    print('primary quadrics and exterior ratios',float(d),float(l))
    assert 4080<d<4100 and 107<l<110
for k,m,e in [(899,A,1),(F(155,3),0,1),(-F(7,3),0,1),(F(845,3),0,-1),(-F(1,3),0,-1)]:
    z=((m+k)/2+F(7,6)-e*(F(8,41)*k+F(5,213)))/54
    assert z>47 if m else abs(z)<4
assert F(2,1)*(1-899/A)>F(8,5)
assert 2*(1+F(7,3)/A)<F(201,100)
assert F(201,100)*F(5,2)/F(199,100)<F(16,10)**2
assert 9*(1+F(16,10))**2<64
assert 9000/(43**2*F(999,1000))+4+64/A<9
vmin=1/(2+A*(F(11,82)/F(137,100))**2)
vmax=1/(2+A*(F(11,82)/F(138,100))**2)
assert F(2,100)<vmin<vmax<F(25,1000)
assert F(25,1000)**2*2*A*(F(11,82)/F(137,100))**2/(47-F(24,1000))**2<F(1,1000)
assert (2-2*899/A-4*(F(845,3)/A)**2)*43**2-17>2800
assert F(3,2)*F(95,100)*r/n>5600
assert n*2*vmin*(1-2*vmax)>2800
assert 650*(650+7)<(700*F(15,16))**2
assert 650*4<9000
print('All checks passed')
