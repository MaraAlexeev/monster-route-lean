# SPDX-License-Identifier: Apache-2.0
"""Check the lattice choices and triangular exponents in LeechProbes.md."""
from itertools import product


def vectors(t,u,p):
    # Coordinates scaled by 1/sqrt(8). Two octads 0..7 and 4..11 intersect in 4.
    d = [-2] * 8 + [0] * 16
    if t == 3:
        d[7] = 2
        d[8] = 4
    for sig in product([-2,2], repeat=8):
        e = [0] * 4 + list(sig) + [0] * 12
        if u == 3:
            e[0] = 4
        if e[8] != -2 or sum(e) % 8:
            continue
        if sum(a*b for a,b in zip(d,e)) == 8*(p-t-u):
            assert sum(d)%8 == 0 and sum(x*x for x in d)==16*t
            assert sum(e)%8 == 0 and sum(x*x for x in e)==16*u
            assert sum((a+b)**2 for a,b in zip(d,e))==16*p
            return d,e
    raise ValueError((t,u,p))

cases = {12:[2],14:[2],15:[3],16:[2,3],17:[3],18:[2,3,4]}
rows = {2:(2,2),3:(3,2),4:(3,3)}
for w, columns in cases.items():
    splits = set()
    for p in range(2,6):
        q = w-p
        splits.update((p-q,q-p))
        for level in columns:
            t,u = rows[level]
            d,e = vectors(t,u,p)
            b = 2*(t+u)-p
            m = 2*(t-u)
            r = q-b
            # Untwisted starting levels and twice the earliest twisted level.
            starts = [2-sign*m//2 for sign in (1,-1) if p+b+sign*m==8]
            if level < 4:
                assert min(starts) == level and r+2 > 2*level
                if level == 2:
                    assert r%2 == 0 and len(starts)==2
            else:
                assert not starts and r+2 == 2*level and r==6
                assert 3*(-1)**5*2 == -6
    assert len(splits)==8
    print('Weight',w,'verified starting levels',columns,'on',len(splits),'splits.')
