# AI-generated · Original model unverified · Created 2026-12-26 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""Checks for the December 26 research note. Run with assertions and Python 3.10+.
The small overlap model is defined by appd.py in the same directory.
No external dependencies. This does not enumerate the full return group.
"""
from appd import (Counter, O, basis, bits, charts, code, combinations, common,
                  index, links, maps, move, negate, octads, ray, roots, sextets,
                  span)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def line(i,j):
    x,y=roots[i],roots[j]
    d=dot(x,y)
    if d == 0:
        return None
    assert abs(d)==16
    k=index[ray(tuple(a-d//16*b for a,b in zip(x,y)))]
    return tuple(sorted((i,j,k)))

tri={t for i,j in combinations(range(120),2) if (t:=line(i,j)) is not None}
assert len(tri)==1120
pivots={}
for t in tri:
    m=sum(1<<i for i in t)
    assert all((m&v).bit_count()%2==0 for v in basis)
    while m:
        k=m.bit_length()
        if k not in pivots:
            pivots[k]=m
            break
        m^=pivots[k]
assert 120-len(pivots)==8
print("Triangle equations:",len(tri),"rank",len(pivots),"independent sign bits",120-len(pivots))

# Compute the complete orbit inside one chart under legal moves preserving it.
assert len({a&O for a in code})==128
preserving=[B for B in sextets if O in (B[0]^b for b in B[1:])]
assert len(preserving)==35
perms=[[index[move(r,B)] for r in roots] for B in preserving]
perms.extend([[index[negate(r,(1<<i)+128)] for r in roots] for i in range(7)])
seen={min(tri)}
queue=list(seen)
for t in queue:
    for p in perms:
        u=tuple(sorted(p[i] for i in t))
        if u not in seen:
            seen.add(u)
            queue.append(u)
assert seen==tri
fixed=[a for a in code if not a&7]
columns=[tuple((a>>i)&1 for a in fixed) for i in range(24)]
assert len(set(columns))==22 and columns[0]==columns[1]==columns[2]
assert sum(a&7==7 for a in octads)==21
print("One triangle orbit inside O. Sign subgroup size",len(fixed),". Coordinate octads through 123: 21.")

# The four distinguished rays in each of the 896 charts connect every
# duplicated odd ray to a common triangle. Check the formula directly.
w=tuple(1 if i<8 else -1 for i in range(24))
a=[tuple((-3 if i==j else 1)*v for i,v in enumerate(w)) for j in range(24)]
assert all(dot(x,y)==16 for x,y in combinations(a,2))
assert len({B[0] for B in charts})==896
for j,B in enumerate(charts):
    cols={ray(negate(a[i],f)) for i in bits(B[0]) for f in span(B[1:])
          if f.bit_count()%8==0}
    assert len(cols)==64 and cols=={x for x in maps[j] if x[0]&1}
cases=Counter()
for r,L in links.items():
    if not r[0]&1:
        continue
    i,=[k for k,x in enumerate(r) if abs(x)==3]
    x=r if r[i]==a[i][i] else tuple(-t for t in r)
    t=sum(v!=z for v,z in zip(x,a[i]))//4
    assert t in (0,2,4)
    cases[t]+=1
    if t==0: continue
    for j,k in combinations(L,2):
        H=charts[j][0]&charts[k][0]
        assert H>>i&1
        q=i if t==2 else next(h for h in bits(H&O) if h!=i)
        assert abs(dot(x,a[q]))==16
        z=ray(tuple(v-dot(x,a[q])//16*b for v,b in zip(x,a[q])))
        assert z in common[j,k] and z[0]%2==0
print("Distinct odd rays by number of flipped blocks:",sorted(cases.items()))
print("Each repeated nonanchor odd ray has a common dependent triangle with an anchor.")
