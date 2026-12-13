# SPDX-License-Identifier: Apache-2.0
"""Positive-weight Virasoro primary counts used in LowPowers through SixthOrder."""
from math import comb

def multiply(x,y):
    return [sum(x[i] * y[j-i] for i in range(j+1)) for j in range(10)]

# Product (1-q^n) times q(j-744) = E4^3 prod(1-q^n)^(-23) - 744 q prod(1-q^n).
E = [1]+[240*sum(i**3 for i in range(1,k+1) if k%i==0) for k in range(1,10)]
series = multiply(multiply(E,E),E)
correction = [0,744]+[0]*8
for k in range(1,10):
    series = multiply(series,[comb(22+i//k,22) if i%k==0 else 0 for i in range(10)])
    correction = multiply(correction,[int(i==0)-int(i==k) for i in range(10)])
counts = [a-b for a,b in zip(series,correction)]
assert counts[0:2]==[1,-1] # Vacuum Verma module minus the translation null.
assert counts[2:8]==[196883,21296876,842609326,19360062527,312092484374,3898575000125]
assert all(n>0 for n in counts[2:])
print('Primary counts at weights 2 through 9:',counts[2:])

# Minimum of 2n^2+2n+(2-n)j over integers n>=1. For j<=20,
# the bound increases strictly for n>=5.
def bound(n,j):
    return 2*n*n+2*n+(2-n)*j
assert all(bound(n,j)>0 for n in range(1,6) for j in range(20))
assert [n for n in range(1,6) if bound(n,20)<=0]==[4,5]
print('First scalar gap in this bound at 20 stress differences, with 4 or 5 pairs.')
