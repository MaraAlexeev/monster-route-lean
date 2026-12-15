# SPDX-License-Identifier: Apache-2.0
"""Check all 24 trace equations directly from TwoEnergies §2. Standard library."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

t = F(1,15)
n = F(29,75)
b = F(28,15)
h = [0, t, F(2,5), F(2,3)]
d = [57477,129168,8671,1566]
W = dict(zip(combinations_with_replacement([1,2,3],3),
             [191283456,24764376,2913456,0,1664832,0,0,0,0,68208]))
W.update({(0,i,i):v for i,v in enumerate([F(2485765296,29),173350632,5977608,459816])})

def trace(i,p,q):
    """T(x^p,y,x^q,y) with x=e-tj and unit y in block i."""
    r = h[i]-t
    x2 = b*r+n/3  # action of x^2 on y
    if p<q:
        return trace(i,q,p)
    if (p,q)==(0,0):
        return 4620
    if (p,q)==(1,0):
        return 900*r
    if (p,q)==(2,0):
        return 166*x2+50*r*r+52*n
    if (p,q)==(1,1):
        return 332*r*r-116*x2+52*n
    def tree(a,c,m,f,g):
        # 0 means x, 1 means y. Count y's in the end pairs.
        if m:
            return r*x2
        if a+c == 1:
            return r**3
        return b*x2+n*r/3
    word = [0]*p+[1]+[0]*q+[1]
    value = 8*n*(b+3*r)
    for k in range(5):
        a,c,m,f,g = word[k:]+word[:k]
        value += 30*tree(a,c,m,f,g)+4*tree(a,f,m,c,g)-22*tree(a,g,m,c,f)
    return value

def row(i,p,q):
    full = sum(comb(p,a)*comb(q,b)*t**(p+q-a-b)*trace(i,a,b)
               for a in range(p+1) for b in range(q+1))
    val = full
    for l,r in [(2,F(2,5)),(0,F(58,5))]:
        val -= (2-abs(l-h[i]))**2/r*(l**p*h[i]**q+l**q*h[i]**p)
    return val*d[i]

for i in range(4):
    for p,q in [(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)]:
        actual = sum(h[j]**p*h[k]**q*W.get(tuple(sorted((i,j,k))),0)
                     for j in range(4) for k in range(4))
        assert actual==row(i,p,q), (i,p,q,actual,row(i,p,q))
print("All 24 identities verified directly from the full-space traces.")
