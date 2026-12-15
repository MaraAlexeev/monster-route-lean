# SPDX-License-Identifier: Apache-2.0
"""Which coefficients are forced by two orders of the line product?"""
import fromflag as f
from itertools import combinations_with_replacement
import numpy as np

def cover():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    start,end=552,49128
    u=[np.arange(len(f.short))]
    w=[f.omega]
    for _ in range(12):
        u.append(f.perm[u[-1]])
        w.append(f.singer(w[-1]))
    parent=list(range(end))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    # Join the columns linked by a known rotated translation.
    for j in range(1,13):
        for i in np.flatnonzero(u[-j][start:end]>=end)+start:
            _,_,d,E=f.short[i]
            target=E^(f.code[d]&f.code[w[j]&f.m])
            h=f.index[f.pauli(d^(f.omega if target.bit_count()&2 else 0),target)]
            assert (i-start)//64==(h-start)//64 and u[-j][h]>=end
            parent[root(i)]=root(h)
    visibility={}
    for i in range(start,end):
        views=visibility.setdefault(root(i),{})
        for j in range(1,13):
            if u[j][i]>=end:
                views[j]=i
    assert len(visibility)==1296
    assert sum(not v for v in visibility.values())==150
    # Round one gives all component pairs that share a view.
    known=set()
    todo=[]
    for b in range(start,end,64):
        visible={root(i) for i in range(b,b+64) if visibility[root(i)]}
        for r,s in combinations_with_replacement(sorted(visible),2):
            if visibility[r].keys() & visibility[s].keys():
                known.update([(r,s),(s,r)])
            else:
                todo.append((r,s))
    assert len(known)==1824*2-(1296-150) and len(todo)==24
    # Round two can read a coefficient through an already settled octad.
    def resolves(r,s):
        b=start+64*((s-start)//64)
        for j in visibility[r]:
            for h in range(b,b+64):
                if root(h)!=s:
                    continue
                q=u[j][h]
                if not start<=q<end:
                    continue
                a=start+64*((q-start)//64)
                if all((root(z),root(q)) in known
                       for z in range(a,a+64) if u[-j][z]>=end):
                    return True
        return False
    assert all(resolves(r,s) or resolves(s,r) for r,s in todo)
    print('All visible entries covered by 1824 direct and 24 indirect comparisons.')

if __name__=='__main__':
    cover()
