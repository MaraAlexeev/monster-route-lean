# SPDX-License-Identifier: Apache-2.0
"""Certify the saved orders by exponentiation. No .order() calls in verify().
Pass --flag for a second, slower experiment using a different incident pair.
"""
import sys
from itertools import product
from crayon import MM0, V, U, X, start, primes, OGG
from incidence import make_cube

def verify():
    H=MM0('p',43549632)
    assert U**13==X**3==H**3==MM0()
    assert U**H==U**3 and X**H==X
    table=make_cube()
    pieces=[U**i*X for i in range(13)]
    v=start+V('X',1,3)+V('Z',513,17)
    checked=0
    for t,n in sorted(table.items()):
        orbit=[tuple(b*v%13 for v in t[i:]+t[:i]) for i in range(3) for b in (1,3,9)]
        assert all(table[s]==n for s in orbit)
        if t!=min(orbit):continue
        a,i,j=t
        g=pieces[a]*pieces[i]*pieces[j]
        assert n>0 and g**n==MM0()
        for p in primes([n]):
            assert v*(g**(n//p))!=v
        checked+=1
    assert checked==253
    print(checked,"orbit representatives verified for",len(table),"words")

def flag():
    from mmgroup.bimm import P3_BiMM
    from mmgroup import MM
    y=P3_BiMM(['P0','L1']).decompose()[0]
    assert y.order()==3
    pieces=[MM(U)**i*y for i in range(13)]
    table={}
    for a,i,j in product(range(13),repeat=3):
        if (i,j,a) in table:n=table[i,j,a]
        elif (j,a,i) in table:n=table[j,a,i]
        else:n=(pieces[a]*pieces[i]*pieces[j]).order()
        table[a,i,j]=n
    full=[]
    for a in range(13):
        seen=primes([table[a,i,j] for i in range(13) for j in range(13)])
        print('L1',a,'missing',sorted(set(OGG)-set(seen)))
        if seen==OGG:full.append(a)
    assert full==[1,5,8,12]

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    verify()
    if '--flag' in sys.argv:flag()
