# AI-generated · Original model unverified · Created 2026-12-26 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""The restricted defect experiment. Python 3.10+ with assertions enabled.
Only flips on the 10 indicated pairs per sextet are allowed. All other moves
are the positive lifts. The result is not a test for arbitrary signed lifts.
"""
from appd import (O, charts, maps, loose, bits, roots, index, negate, octads,
                  through, combinations, orbit, Counter)
assert min(m.bit_count() for m in orbit if m) == 56
def translate(i,t):
    return index[negate(roots[i],t)]
tests=0
for b,m in zip(charts,maps):
    H=b[0]
    special,=bits(H & ~O)
    # At exceptional coordinate special the input is the all-positive row
    # with two of the 5 singletons reversed, up to global reversal.
    w=tuple(1 if i<8 else -1 for i in range(24))
    a=tuple(-3*s if i==special else s for i,s in enumerate(w))
    J={m[x] for x in m if x in loose}
    assert len(J)==10
    assert {m[negate(a,j|k)] for j,k in combinations(b[1:],2)}==J
    moves=[]
    for t in b[1:]:
        h=H|t
        # There is an unmodified sextet containing the two blocks
        # inside and outside O, with a third block completing O.
        p=h&O
        assert p.bit_count()==4 and h^p in through[p] and O^p in through[p]
        invol={i:translate(i,h) for i in J}
        assert sum(v in J for v in invol.values())==6
        assert all(k!=v for k,v in invol.items())
        moves.append(invol)
    # Invariance under both would force an entire orbit in J. Every
    # candidate leaves J after at most two steps, for every pair of moves.
    for g,h in combinations(moves,2):
        for x in J:
            assert g[x] not in J or h[x] not in J or h[g[x]] not in J
        tests+=1
print('All', tests, 'pairs of loop tests eliminate every nonempty local defect subset.')
print('Each single loop leaves three disjoint pairs in the ten susceptible positions.')
