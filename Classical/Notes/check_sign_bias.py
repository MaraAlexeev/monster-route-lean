# SPDX-License-Identifier: Apache-2.0
"""Verify the fifth-trace contraction and rule out t >= 1/120 in the small branch."""
from collections import Counter
from fractions import Fraction as F

def trees(perm):
    sums = Counter()
    for i in range(5):
        word = ('wwzaz'*2)[i:i+5]
        u = ''.join(word[int(j)-1] for j in perm)
        if u[2]=='a':
            sums['square' if u[0]==u[1] else 'L'] += 1
        else:
            pair = u[:2] if 'a' in u[:2] else u[3:]
            sums['M' if u[2] in pair else 'B'] += 1
    return sums

def metric(step):
    values = Counter()
    for i in range(5):
        word = ('wwzaz'*2)[i:i+5]
        if 'a' not in (word[0],word[step]):
            values['r' if word[0]==word[step] else 'one'] += 1
    return values

assert trees('12345')==trees('14325')==dict(M=2,B=2,L=1)
assert trees('15324')==dict(B=4,square=1)
assert metric(1)==metric(2)==dict(r=1,one=2)
B = F(6929,3)
L = 899-B
assert F(496,3)-2*(F(89,3)+4)==98
def rhs_over_r(r):
    return F(8383488,r)-F(250,3)
for r in (1,2,96256):
    constant = (F(148,3)-B)*B+F(1085+965*r,9)
    assert (101*L-62*B)/3+F(215*r+430,9)-constant-B*L==r*rhs_over_r(r)
assert rhs_over_r(96256)==F(22*92+98,564)
print("Cyclic columns and scalar coefficients verified, including the Ising case.")

N = 196883
A = 2*B
k = F(74,3)
c = (899-k)/A
beta = F(3874,1000)
assert beta**2>F(92**2,564)

def z(r,t):
    return B-k-r*((A-k)/N+c*t*t)
gaps = []
for r in range(97328,98492,32):
    h = min(r+31,98491)
    for i in range(20,39):
        t,u = F(i,2400),F(i+1,2400)
        vmin = (rhs_over_r(h)-22*u*beta)/98-u*u
        assert vmin > 0
        abs_z = max(0,z(h,u),-z(r,t))
        lower = F(N,N-r)*abs_z**2 + (c*r*t)**2*vmin
        upper = 729*(1-F(r,N)-r*t*t/A)
        gaps.append(lower-upper)
assert len(gaps)==703 and min(gaps)>3
print(len(gaps), "rational boxes, all gaps exceed 3. Small branch t < 1/120.")
