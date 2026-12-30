# AI-generated · Original model unverified · Created 2026-12-26 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""One fixed octad, its 896 triple-and-five-singleton sextets, all six block
choices each. Python 3.10+, standard library, assertions enabled.
Only the added 256-mark orbits are compared, not iterated words.
The last check deliberately breaks the OneReturn condition."""
from collections import Counter, defaultdict
from itertools import combinations

if not __debug__:
    raise RuntimeError("Please enable assertions")

# Same three generating sextets as TwoHexagons/one_mark.py, numbered from 1.
frames = [
    [(1,2,3,4),(5,6,7,8),(9,10,11,12),(13,14,15,16),(17,18,19,20),(21,22,23,24)],
    [(1,2,5,9),(7,11,13,16),(8,12,17,20),(6,10,21,22),(4,15,18,23),(3,14,19,24)],
    [(1,3,4,5),(2,6,7,8),(10,15,19,21),(9,16,20,22),(12,14,17,23),(11,13,18,24)]]
def span(L):
    s={0}
    for x in L:
        s |= {y^x for y in s}
    return s
def mask(B): return sum(1<<(i-1) for i in B)
def bits(x): return tuple(i for i in range(24) if x>>i&1)
def names(B): return [tuple(i+1 for i in bits(b)) for b in B]
O=255
code=span(mask(a)^mask(b) for F in frames for a,b in combinations(F,2))
octads=sorted(x for x in code if x.bit_count()==8)
through=defaultdict(list)
for x in octads:
    for b in combinations(bits(x),4):
        t=sum(1<<i for i in b)
        through[t].append(t^x)
sextets={tuple(sorted([t]+v,key=lambda x:(-(x&O).bit_count(),x))) for t,v in through.items()}
charts=sorted(B for B in sextets if (B[0]&O).bit_count()==3)
assert len(code)==4096 and len(octads)==759 and len(sextets)==1771 and len(charts)==896

def ray(v): return min(v,tuple(-x for x in v))
def move(v,B):
    w=list(v)
    for t in B:
        block=bits(t)
        s=sum(w[i] for i in block)//2
        for i in block:
            w[i]=(w[i]-s)*(-1 if t==B[0] else 1)
    return ray(tuple(w))
def negate(v,t): return ray(tuple(-a if t>>i&1 else a for i,a in enumerate(v)))

roots=[tuple(4 if i==a else 4*s if i==b else 0 for i in range(24))
       for a,b in combinations(range(8),2) for s in (-1,1)]
H=[x for x in range(128) if x.bit_count()%2==0]
roots += [tuple(-2 if x>>i&1 else 2 for i in range(8))+(0,)*16 for x in H]
index={ray(r):i for i,r in enumerate(roots)}
# Eight independent generators of the old switch orbit on O.
def switch(y):
    a=[sum(x*b for x,b in zip(r,y)) for r in roots]
    assert all(x%8==0 for x in a)
    return sum((x//8%2)<<i for i,x in enumerate(a))
basis=[switch([2*int(i==a or i==7) for i in range(8)]) for a in range(6)]
basis.extend([switch([4]+[0]*7),switch([1]*8)])
orbit=span(basis)
assert Counter(x.bit_count() for x in orbit)=={0:1,56:120,64:135}
def restrict(ids):
    return {sum((x>>k&1)<<n for n,k in enumerate(ids)) for x in basis}

# Negating another block differs by a diagonal negation before the move.
# Its restriction to O is even, so it permutes the 120 rays and switch orbit.
for t in range(256):
    if t.bit_count()%2==0:
        perm=[index[negate(r,t)] for r in roots]
        assert sorted(perm)==list(range(120)) and restrict(perm)<=orbit
assert all(((b^B[0])&O).bit_count()%2==0 for B in charts for b in B)

# Each entry of 4 times a chart projector inside a block of size k on O:
# diagonal k, off diagonal k - 2([a in O] + [b in O]). Encode both signs.
def projector(B):
    plus=minus=0
    for t in B:
        k=(t&O).bit_count()
        assert k in (1,3)
        for a,b in combinations(bits(t),2):
            s=k-2*((a<8)+(b<8))
            assert abs(s)==1
            if s==1: plus |= 1<<(24*a+b)
            else: minus |= 1<<(24*a+b)
    return B[0],plus,minus
P=list(map(projector,charts))
def trace16(i,j):
    if j==896: return 56 # 4*(3*3+5*1) against the starting octad
    a,p,m=P[i]
    b,q,n=P[j]
    return (40+4*(a&b).bit_count()
            +2*((p&q).bit_count()+(m&n).bit_count()-(p&n).bit_count()-(m&q).bit_count()))

maps=[{move(r,B):k for k,r in enumerate(roots)} for B in charts]+[index]
links=defaultdict(list)
for i,d in enumerate(maps):
    assert len(d)==120
    for r in d: links[r].append(i)
common=defaultdict(list)
for r,L in links.items():
    for pair in combinations(L,2): common[pair].append(r)
counts=Counter()
for i,j in combinations(range(897),2):
    I=common.get((i,j),())
    t=trace16(i,j)
    counts[len(I),t]+=1
    # 1024 times the dot product is t+16*(len(I)-2*weight).
    if len(I)<4:
        assert 16*len(I)<=t<=256-16*len(I)
    else:
        assert len(I)==12 and t==64
        F=span(restrict([maps[i][r] for r in I]))
        assert len(F)==16 and span(restrict([maps[j][r] for r in I]))==F
        assert max(map(int.bit_count,F))<=8
print('Pairs of distinct charts:',sum(counts.values()), sorted(counts.items()))

# Changing one incidence on each of these rays cannot touch a 12-overlap.
# Every affected triangle has its own parity invariant under both switch sets.
loose={r for r,L in links.items() if r[0]&1 and
       all(len(common[pair])<=3 for pair in combinations(L,2))}
assert len(loose)==4480 and all(len(loose.intersection(d))==10 for d in maps[:-1])
for u in loose:
    i,j=links[u]
    I=common[i,j]
    assert len(I)==3 and len(loose.intersection(I))==1
    for k in (i,j):
        assert all(w.bit_count()%2==0 for w in restrict([maps[k][r] for r in I]))
print('Independent triangle discrepancies:',len(loose))

# One explicit involutory lift. In chart 0 change the sign on the pair
# r <-> u. For all duplicate choices use the SAME external u and its preimage.
A=charts[0]
r=ray((2,2,2,-2,-2,2,2,2)+(0,)*16)
u=move(r,A)
assert u in loose and move(u,A)==r
i,j=links[u]
print('Witness charts:',names(A),names(charts[j]))
print('Shared ray:',u)
for b in A:
    B=(b,)+tuple(c for c in A if c!=b)
    v=move(u,B)
    assert v in index and move(v,B)==u

# h negates an octad. Represent it by two unchanged lifts of another sextet.
h=A[0]^A[1]
C=next(B for B in sorted(sextets) if B!=A and sum((b&h)==b for b in B)==2)
U,V=[(b,)+tuple(c for c in C if c!=b) for b in C if b&h==b]
returned=[]
for v in map(ray,roots):
    x,bit=v,0
    for B in [A,U,V,A,U,V]:
        if B==A and x in (r,u): bit ^= 1
        x=move(x,B)
    assert x==v
    if bit: returned.append(v)
assert set(returned)=={r,negate(r,h)} and len(returned)==2
print('Actual return flips two signs. Dot product 31/16. OneReturn fails.')
