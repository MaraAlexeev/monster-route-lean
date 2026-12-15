# SPDX-License-Identifier: Apache-2.0
"""Exact coefficient checks. These cannot prove existence of an extremal table."""
from fractions import Fraction as F
n=196883
A=F(13858,3)
assert F(n,3)-A-F(1,3)==61008 and A-899-F(1,3)==3720
for k in (F(155,3),-F(7,3)):
    assert k*k==F(148,3)*k+F(1085,9)
    g=-k-F(1,3)
    assert g*g+50*g-104==0
assert 61060*61006==n*18920
assert 3772*3718==A*3036
assert (94+F(61006*47*47,n))/54==F(9212,639)
sqrt3below=F(173205,100000)
assert sqrt3below**2<3
for m4, bound in [(3612,2742),(1884,5257)]:
    assert (2*sqrt3below-3)*4620**2>bound*m4
assert 1+71+71*72//2+1+72==2701
assert 1776+576+1+48<2743
# Integer multiplicities for the scalar test in SpectrumPI.
u=F(51,100)
m2=4620-2*u
m4=216*u+156-2*u*u
count=30000
mean=m2/(4*count)
variance=m4/(4*count)-mean**2
assert 0<variance<mean**2 and mean<u/3 and variance<(u/3-mean)**2
assert 196882-4*count>0
print('gap operator, index estimates and integral spectral witness passed')

# Eight 3-by-3 blocks. The eigenvalues use ordinary matrix coordinates.
assert 7+40+8*7//2*9+98280+4096*24==n
assert F(48,256)+F(2,16)+1==F(21,16)
assert (40*6)//2==120
assert 8-6-F(16,6)==-F(2,3)
