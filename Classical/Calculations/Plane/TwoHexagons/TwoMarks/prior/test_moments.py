# AI-generated · Original model unverified · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
from appd import maps,common,orbit,span,restrict,basis,roots
from collections import Counter
from itertools import combinations
from functools import lru_cache
cols=[sum(((b>>i)&1)<<j for j,b in enumerate(basis)) for i in range(120)]
assert len(set(cols))==120 and min(cols)>0
tri=[(i,j,k) for i,j,k in combinations(range(120),3) if cols[i]^cols[j]^cols[k]==0]
assert len(tri)==1120
def dot(i,j): return sum(a*b for a,b in zip(roots[i],roots[j]))
assert all(abs(dot(i,j))==abs(dot(j,k))==abs(dot(k,i))==16 and dot(i,j)*dot(j,k)*dot(k,i)<0 for i,j,k in tri)
@lru_cache(None)
def check(m,F):
    tri=[(1<<i)+(1<<j)+(1<<k) for i,j,k in combinations(range(m),3) if all((((w>>i)^(w>>j)^(w>>k))&1)==0 for w in F)]
    hist=Counter((w.bit_count()) for w in F)
    moment=Counter()
    for x in range(1<<m):
        errors=sum((x&t).bit_count()&1 for t in tri)
        s3=sum((m-2*(x^w).bit_count())**3 for w in F)
        assert s3==len(F)*(6*len(tri)-12*errors)
        moment[errors]+=1
    return (m,len(tri),str(hist),str(moment))
out=Counter()
for (i,j),I in common.items():
    m=len(I)
    if m<3: continue
    F=frozenset(span(restrict([maps[i][r] for r in I])))
    assert F==span(restrict([maps[j][r] for r in I]))
    if m==12:
        trans={0:0}
        for r in I:
            k=cols[maps[i][r]]
            if k not in trans: trans.update({j^k:a+len(trans) for j,a in trans.items()})
        assert len(trans)==16
        p=sorted(range(m),key=lambda j:trans[cols[maps[i][I[j]]]])
        F=frozenset(span(restrict([maps[i][I[b]] for b in p])))
    out[check(m,F)]+=1
print(out,check.cache_info())
print('full moment',sum((120-2*w.bit_count())**3 for w in orbit)//len(orbit))
