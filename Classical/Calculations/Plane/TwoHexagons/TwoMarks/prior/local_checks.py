# AI-generated · Original model unverified · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""Incidence counts behind the 11-step proposal and an independent 5-step obstruction.
Python 3.10+, standard library. This file does NOT enumerate the triangle graph.
"""
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
with redirect_stdout(StringIO()):
    import appd as a
if not __debug__: raise RuntimeError("Run without -O.")

# Universal binomial design parameters and the pairs for a transfer into O.
triples=a.Counter()
flips=a.Counter()
for block in a.octads:
    for P in a.combinations(a.bits(block),3):
        p=sum(1<<v for v in P)
        if (block&a.O).bit_count()==4:
            triples[p]+=1
    for v in a.combinations(a.bits(block), 4):
        four=sum(1<<i for i in v)
        for i in v: flips[four^(1<<i),i]+=1
assert len(flips)==4*10626 and set(flips.values())=={5}
for T in a.combinations(range(24),3):
    p=sum(1<<i for i in T)
    if (p&a.O).bit_count()<3:
        assert triples[p]==(2,7,15)[(p&a.O).bit_count()]
print("Every 3-set off the starting octad extends to 2, 7, or 15 octads meeting it in four.")
# Parity at one tetrad is sufficient. An odd number of minus signs on
# four entries of magnitude two leaves exactly one nonzero coordinate.
for v in product((-2,2),repeat=4):
    if v.count(-2)%2:
        assert sorted(abs(x-sum(v)//2) for x in v)==[0,0,0,4]
for x in product((-3,-1,1,3),repeat=4):
    if sum(x)%4==2:
        assert all((v-sum(x)//2)%2==0 for v in x)
print("Checked the two four-coordinate reflection rules.")

# The constant from the full cubic moment.
assert len(a.orbit)==256
assert a.Counter(w.bit_count() for w in a.orbit)=={0:1,56:120,64:135}
assert sum((120-2*w.bit_count())**3 for w in a.orbit)==256*6*1120
print("One full chart gives 6 x 1120 ordered triples.")

# This second witness is distinct from escape.py. Count only sextet row changes.
def row(B):
    b=a.mask(B)
    return (b,*a.through[b])
g,h,q=map(row,[(1,3,4,9),(6,16,20,21),(3,4,9,10)])
r=a.ray(tuple((i==8)*4-(i==9)*4 for i in range(24)))
assert a.move(r,q)==r
assert r not in a.index and all(a.move(r,(b,*s)) not in a.index for b,s in a.through.items())
assert sorted((b&a.O).bit_count() for b in q)==[0,0,2,2,2,2]
wrong=[]
for x in a.index:
    y=x
    for B in (g,h,q,h,g):
        if B==q and y==r:
            wrong.append(x)
        y=a.move(y,B)
    assert y in a.index
assert wrong==[a.ray((4,4)+(0,)*22)]
print("One altered lift at 4(e9-e10) passes every return of length <=4 and fails g,h,q,h,g.")
