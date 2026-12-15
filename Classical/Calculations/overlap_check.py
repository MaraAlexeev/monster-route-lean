# SPDX-License-Identifier: Apache-2.0
"""Integer and rational checks for OverlapReview.md."""
from fractions import Fraction as F

n=196883
A=F(13858,3)
q=F(9626,20787)
r=F(8464,564)
C=F(3718**2,3*282**2)
R2=F(251472,131)
eta=C*(2-2*F(845,3)/A-4*(F(845,3)/A)**2)
assert eta==F(400882196,3713329)
assert 2*(n-2)*3732//eta==13612004
assert 3732*(98579+F(10168,47))//eta==3415267
assert C*(1-q)/A*(1-R2/(4*A*n))>F(67,10000)
assert 12*F(22,7)**2/156**2<F(49,10000)
assert C*(1-q)/A*R2*(1-R2/(4*A*n))>F(1292,100)
assert 4*r<F(31,4)**2
assert F(644,3)*r+F(2050,9)<59**2
assert 19024+3036*r<65000
assert 2000*59**2<2639**2
assert A*2000/n<47 and 899**2*2000/n<91**2
assert A-899-2639>1081 and (A-899)/2-47>1813
assert (1081-1064)*(1813-1064)>91**2
assert A/n<F(1,42) and (899-F(155,3))*59/A<11
assert 2*(52+F(40**2,42)+11*40)<1064
assert C*(1-q)/A*149000*(1-F(149000,4)/(A*n))>1000
assert (A+F(2,3))/3==1540
assert C/A*(1-(1540+F(149000,4*40**2))/A)>F(1,121)
assert 121000<348**2
assert F(118*348**2,1064*40)<F(37,2)**2
assert R2>1919 and 78**2*2>110**2
assert 16*65000*1000*121**2<564**2*84**4

v=[96,92,87,86,86,85,84,83,81,80,77,75]
z2=[53,53,53,54,54,55,56,57,59,60,62,64]
for i,(g,w) in enumerate(zip(v,z2)):
    t=348*(1-F(sum(v[:i]),12*84))
    x=F(37,2)+F(31,4)*348*(i+1)/(12*84)
    z=F(w,2)
    m=min(x*x,z*z)
    assert t>0
    assert 3*z*z>=x*x+8*(52+t*t/(42*z*z)+11*t/z)
    assert g*g<=110**2*(1-m/1919)
    print(i+1,round(float(t),3),round(float(x),3),float(z),g)
assert sum(v)>12*84
print('Sum',sum(v),'versus',12*84)
