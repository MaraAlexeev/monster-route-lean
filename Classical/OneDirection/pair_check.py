# SPDX-License-Identifier: Apache-2.0
"""Check the mixed traces in PairRoute and the tolerances in FirstPair.
Only the stated trace polynomials are evaluated in these coordinates.
The four-dimensional space is not a proposed model of the trace laws.
"""
from fractions import Fraction as Q
from itertools import permutations

if not __debug__:
    raise SystemExit('Run without -O.')

a,b,o,p=[tuple(Q(i==j) for i in range(4)) for j in range(4)]
weights=(Q(1,4),Q(1,4),Q(23,2),Q(1))

def add(x,y,t=1):
    return tuple(i+t*j for i,j in zip(x,y))

def dot(x,y):
    return sum(u*v*w for u,v,w in zip(x,y,weights))

e=add(a,b)
omega=add(e,o)
# The only nonzero cubic entries needed are axis cubes and pairings
# with p twice. Each requested trace has either zero or two p inputs.
entries={}
for i in range(3):
    entries[i,i,i]=2*weights[i]
    for index in permutations((i,3,3)):
        entries[index]=(Q(1,2),Q(1,2),Q(1))[i]

def primary(x):
    return add(x,omega,-dot(x,omega)/12)

def star(x,y):
    out=[Q(0)]*4
    for (i,j,k),v in entries.items():
        out[k]+=v*x[i]*y[j]/weights[k]
    return primary(out)

def tr(word):
    # Split off L_omega=2I. The remaining full traces on primary
    # arguments, including excursions to the scalar line, are in §2.
    if not word:
        return Q(196884)
    for i,x in enumerate(word):
        if dot(x,omega):
            return (dot(x,omega)/6*tr(word[:i]+word[i+1:])+
                    tr(word[:i]+(primary(x),)+word[i+1:]))
    if len(word)==1:
        return Q(0)
    if len(word)==2:
        return 4620*dot(*word)
    if len(word)==3:
        return 900*dot(star(*word[:2]),word[2])
    x,y,z,v=word
    return (166*(dot(star(x,y),star(z,v))+dot(star(x,v),star(y,z)))
            -116*dot(star(x,z),star(y,v))
            +Q(322,3)*(dot(x,y)*dot(z,v)+dot(x,v)*dot(y,z))
            +Q(40,3)*dot(x,z)*dot(y,v))

assert (tr((a,b)),tr((a,a,b)),tr((a,b,b)),tr((a,a,b,b)))==(Q(1271,4),Q(403,8),Q(403,8),Q(197,32))
assert tr((a,a,b,b))-tr((a,a,b))/8+tr((a,b))/256==23*Q(7,32)**2
assert (tr((p,p)),tr((e,p,p)),tr((e,e,p,p)),tr((e,p,e,p)))==(4620,1210,542,260)
poly=lambda x,y:(x+y-1)*(x+y-Q(1,4))+Q(9,16)*(x-y)**2
assert all(poly(x,y)==0 for x,y in [(Q(1,2),Q(1,2)),(Q(1,8),Q(1,8)),(Q(1,16),Q(9,16))])
assert poly(0,1)==Q(9,16) and poly(2,1)==Q(97,16)
assert (Q(25,8)*542+Q(7,8)*260-Q(5,2)*1210+Q(4620,4))==2*24*poly(0,1)+4*poly(2,1)
assert 23*24==2*276
# Squared slope threshold 8-10^-9. Each cubic loses less than 10^-9.
d=Q(1,10**9)
assert d/(2*Q(282,100)) < Q(2,10**10)
assert Q(282,100)**2<8-d and 32*Q(49,100)**2<Q(282,100)**2
assert Q(49,100)**2>Q(1,5)
assert 8/(4-2*d)**2 < Q(1,2)+d
radius=Q(1,10000)
assert 2*radius<Q(1,512)
assert (3-Q(3,4)*radius**2-4*radius)*radius**2>2*d
print('Common eigenspace 23, score 24, 276 symmetric directions and near-pair thresholds passed.')
