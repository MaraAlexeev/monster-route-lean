# SPDX-License-Identifier: Apache-2.0
"""Exact rational certificate excluding the repaired charge-two spectrum.
Use Python 3.9+ with assertions on. No solver required.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
import mixed_maximum as mm

A, N, lo, hi = Q(13858,3), 196883, -Q(7,3), Q(155,3)
D, R, n = mm.repaired, mm.r, mm.n
I = range(9)
assert __debug__
assert D == [11150,149596,268,10480,21172,292,292,3220,412]
assert R == [Q(i,9)-Q(1,6) for i in I] and n == Q(11,12)
assert min(D) == 268

# Universal upper bound for mean primary squares on any rank >=268 projector.
a, b, z = 899/A, A/N, Q(47,3)
slope = Q(644,3)-899*a-24*(1-a)
assert slope > 0
norm = slope*z+Q(2050,9)-A*b+144+24*b
assert norm < 584
m = Q(169,100)
assert 2*m > a*Q(396,100) and z < Q(396,100)**2
gap = m*m-a*Q(396,100)*m-b-Q(12,268)
assert gap > 0 and gap*gap > Q(584,268)
print('Squared norm bound', norm, '< 584. Mean primary square norm < 1.69.')

# Exact verification of the dual for the transverse Gram matrix.
def pd(M):
    while M:
        assert M[0][0] > 0
        M = [[M[i][j]-M[i][0]*M[0][j]/M[0][0] for j in range(1,len(M))]
             for i in range(1,len(M))]

cert = json.loads((ROOT/'charge_two_certificate.json').read_text())
den = cert['den']
def unpack(name):
    T = cert[name]
    M = [[Q(T[max(i,j)][min(i,j)],den) for j in I] for i in I]
    pd(M)
    return M

L, H = unpack('lower'), unpack('upper')
w = Q(cert['weight5'],den)
assert w>0
def alpha(k):
    return (899-k)/A

def correction(i,j,k):
    return ((int(i==j)*D[i])*(R[i]**2/n-k)
          - D[i]*D[j]*((A-k)/N+alpha(k)*R[i]*R[j]/n))

def gram_coefficient(i,j):
    return (Q(int(i==j==2), D[2]**2) + w*int(i==j==5)
           + alpha(lo)*L[i][j] - alpha(hi)*H[i][j])

# Consecutive fifth differences form a basis of the nullspace of powers 0..4.
U = [[([1,-5,10,-10,5,-1][i-j] if 0<=i-j<=5 else 0) for i in I] for j in range(4)]
assert all(sum(u[i]*R[i]**k for i in I)==0 for u in U for k in range(5))
pd([[sum(gram_coefficient(i,j)*u[i]*v[j] for i in I for j in I) for u in U] for v in U])

# Dual lower bound for the W terms. Test each independent nonnegative variable.
eta = [[Q(v,den) for v in row] for row in cert['dual']]
def delta(i,j,k):
    return (H[i][j]-L[i][j]
           - sum(t*R[j]**p*R[k]**q for t,(p,q) in zip(eta[i],mm.powers)))
margins = [sum(delta(*t) for t in set(permutations(triple)))
           for triple in combinations_with_replacement(I,3) if triple[0] or triple[1]==triple[2]]
assert len(margins)==129 and min(margins)>0
base = sum(L[i][j]*correction(i,j,lo)-H[i][j]*correction(i,j,hi) for i in I for j in I)
mass = sum(D[i]*mm.dot(eta[i],mm.rhs(R[i])) for i in I)
lower = (mass-base)/(1+w*D[5]**2)
assert lower>Q(17,10)**2
print(len(margins), 'orbit tests and three positive definite matrices passed.')
print('At least one transverse average on D2 or D5 has squared norm >=',lower, '> 1.70^2.')
