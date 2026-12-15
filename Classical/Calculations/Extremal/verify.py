# SPDX-License-Identifier: Apache-2.0
"""Exact scalar and Fano-plane checks for 'What can a sign twist change?'."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import isqrt

N, A, k = 196883, Q(13858, 3), Q(74, 3)
c = (899-k)/A
R = Q(744*169,262)
threshold = 27**2/(c*c*R)
assert 42 < threshold < 43
assert 3*(899-Q(155,3))/A == Q(93,169)
assert 1+Q(93,169) == Q(262,169)
assert 899-Q(496,3)+Q(7,3)==736
assert Q(97328,736)*(Q(20,3)-58*4*Q(16,1000)) > 390
assert Q(96256,564)==Q(512,3)
assert Q(96256,736)*(Q(20,3)-58*Q(22,564)) > Q(512,3)
print("reverse reconstruction threshold",threshold, float(threshold))

def ceilroot(z):
    j=isqrt(z.numerator//z.denominator)
    return j if j*j==z else j+1

def bounds(m,S):
    d=Q(N,m)-1164
    def data(t):
        lo,hi=Q(t*N,m)-1164,Q(t*N,m)+1164
        l=(A-k)*lo/N
        u=(A-k)*hi/N
        err=ceilroot(729*hi/d)+c*S*S/d
        rms=ceilroot((729*hi + c*c*A*S*S)/d)
        return l,u,err,rms
    l,u,e,f=data(2)
    g,h,i,j=data(4)
    assert l>e and g>i
    lower=l*g-g*e-l*i-f*j
    upper=27*ceilroot((u+e)*(h+i))
    margin=c*lower-upper
    print("labels",m,"mean bound",S,"margin floor",margin//1)
    return margin

assert 2*98491*Q(16,1000)*Q(15,16)<2955
for size, mean, floor in ((8,1642,388215),(16,1642,53271),(32,0,5484),
                          (8,2955,347456),(16,2955,1026),
                          (32,1642,-30028),(64,0,-7153)):
    assert bounds(size,mean)//1 == floor

# Three choices of pinned label, OddProducts §4. Check by squaring
# only after verifying that the proposed upper bound is positive.
alpha = (A-k)/N
def check_root_below(radicand, upper):
    assert 0 <= radicand and 0 < upper and radicand < upper**2

def check_32():
    S = 1642
    assert 2*Q(98491,120) < S
    D = Q(3*N,32)-Q(3,2)*1164
    nJ = Q(4*N,32)+1164
    assert D > 16711
    check_root_below(729*2, alpha*(Q(2*N,32)-1164)-c*S*S/D-191)
    check_root_below(729*nJ/D, alpha*(Q(4*N,32)-1164)-Q(3,2)*c*S*S/D-467)
    check_root_below(2*(729+c*c*A*S*S/D),262-1164*alpha)
    check_root_below((729*nJ+c*c*A*S*S)/D,167)
    z = 191*467
    assert 4*c*c*z>729
    check_root_below(729*z,c*(z-262*167)-500)
    print("32 labels, general means: 3 T_U / D > 500")

def check_64():
    # SignRank §5, s=0. Both mixed multiplicities must be integers.
    allowed = []
    for r in range(97328,98492):
        rd = r*(N-r)
        skew = (Q(rd,3)-A*r/2)/282
        sym = (Q(7*rd,3)+A*r/2-(899+Q(7,3))*r)/54
        if skew.denominator==sym.denominator==1:
            allowed.append(r)
    assert allowed == [97740,98304]
    assert [N-2*r for r in allowed] == [839+564,839-564]
    def err(t):
        return 564+Q(275*t,64)
    D = Q(3*N,64)-Q(3,2)*564-Q(275*3,64)
    assert D==8370
    check_root_below(729*2,alpha*(Q(2*N,64)-err(2))-92)
    check_root_below(729*2,52-alpha*err(1))
    assert alpha*(Q(4*N,64)-err(4))>273
    assert 729*(Q(4*N,64)+err(4))/D < 34**2
    p = 92*(c-Q(9,100))
    assert p>0
    check_root_below(34**2*(p*p+(52*c)**2),273*p-2025-11)
    print("64 labels, zero means: 3 T_U / D > 11")

check_32()
check_64()

# Unordered lines on seven nonzero triples. The point signs span 16 words.
P=tuple(range(1,8))
lines=tuple(t for t in combinations(P,3) if t[0]^t[1]^t[2]==0)
gauges={tuple(sum((v>>(i-1))&1 for i in L)%2 for L in lines)
        for v in range(128)}
assert len(lines)==7 and len(gauges)==16
for signs in product(range(2),repeat=7):
    orbit={tuple(x^y for x,y in zip(signs,h)) for h in gauges}
    assert sum(sum(word)<=1 for word in orbit)==1

# Edges ordered 01,02,03,12,13,23. Use a,b,c through vertex 0.
vertices=((0,1,2),(0,3,4),(1,3,5),(2,4,5))
labels=set()
for a,b,d in permutations(P,3):
    if a^b==d:
        continue
    labels.add((a,b,a^b,d,a^d,b^d))
assert len(labels)==168
for L in lines:
    flipped=[z for z in labels if any(sorted(z[i] for i in v)==list(L)
                                       for v in vertices)]
    for pin in L:
        sample=[z for z in labels if z[0]==pin and z[1] in L and z[3] not in L]
        assert set(sample)<=set(flipped)
        for r in P:
            assert sum(r not in z for z in flipped)==(0 if r in L else 24)
            assert sum(r not in z for z in sample)==(0 if r in L else 2)
        assert len(flipped)==96 and len(sample)==8

# Test a higher-rank switch with no proper supporting subspace after gauge.
# Given a hyperplane, choose a flipped line not contained in it.
# A three-space through that line cannot contain the other flipped line.
# Its unique defective line therefore rules out support in the hyperplane.
U=tuple(range(1,16))
disjoint=((1,2,3),(4,8,12))
for t in U:
    L=next(L for L in disjoint if any(bin(a&t).count("1")%2 for a in L))
    for x in set(U)-set(L):
        V=set(L)|{x}|{x^a for a in L}
        assert sum(set(M)<=V for M in disjoint)==1
print("128 sign patterns, 16 gauges, 168 labelings, 7 local switches verified")
