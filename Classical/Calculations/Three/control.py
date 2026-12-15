# SPDX-License-Identifier: Apache-2.0
"""Test the maximizing pair, a separate stress that fails, and the Leech counts."""
from fractions import Fraction as F

d = [11150,149596,268,10480,21172,292,292,3220,412]
h = [F(i,9) for i in range(9)]
assert sum(d)==196882
assert max(max(v,(2-v)/11) for v in h)==F(8,9)
assert F(1,6) not in h
assert (10+12*max(h)*F(1,2))/11==F(46,33)<2
assert max(v*v+(2-v)**2/11 for v in h)<1
for c, levels in [(2,h), (22,[2-v for v in h])]:
    c=F(c)
    s=[16407*c,1271*c**2+2310*c,93*c**3+465*c**2+900*c,
       (13*c**4+120*c**3+534*c*c+864*c)/2,
       (7*c**5+100*c**4+740*c**3+2720*c*c+3840*c)/16]
    assert all(sum(n*v**i for n,v in zip(d,levels))+2**i==s[i-1] for i in range(1,6))
    a=2-c/6
    r=c*(24-c)/48
    def primary_moment(i):
        return a**i+sum(n*(v-c/12)**i for n,v in zip(d,levels))
    assert primary_moment(7)-7*a*primary_moment(6)/4 == -637*r**3*a/54-2513*r*r*a**3/36-301*r*a**5/12
    print("Chosen split passes the tested scalar identities at charge",c)

# s=f/2+u with u in U_0, (u,u)=11/4. Coordinates use (f,u) as the basis.
b=F(1,2)
u2=F(11,4)
assert 2*b*b+u2*2/11==2*b and 2*b*2==2
charge=2*(11*b*b+u2)
assert charge==11
actual=b*b*(1271*22**2+2310*22)+2*u2*F(4,11)
expected=1271*charge**2+2310*charge
assert actual==166498 and expected==179201 and actual!=expected
print("Second trace fails at charge",charge,"actual",actual,"required",expected)
N3=1104
N2=(544320-196560-(81-9)*N3)//12
N1=196560-4*N2-9*N3
counts=[196560-N1-N2-N3,N1,N2,N3]
assert min(counts)>0
assert [sum(m*i**k for i,m in enumerate(counts)) for k in [2,4,6]]==[196560,544320,2332800]
print("Leech line counts by absolute pairing 0,1,2,3:", [n//2 for n in counts])
