# SPDX-License-Identifier: Apache-2.0
"""Grade-four zero-mode symmetry calculation, standard library, exact integers."""
from collections import Counter
from itertools import combinations

def mul(x,y):
    if x=='': return y
    if y=='': return x
    return (x,y)

def pair(x,y):
    """Canonical unrooted trivalent tree, after contracting all unit insertions."""
    parts=[]
    def leaves(v):
        if isinstance(v,str):
            return frozenset(v)
        u,w=map(leaves,v)
        assert not u&w
        parts.extend([u,w])
        return u|w
    all_vars=leaves(mul(x,y))
    if not all_vars: return 3,''
    if len(all_vars)==1: return 0,''
    name=lambda vs: ''.join(sorted(vs))
    if len(all_vars)<=3: return 1,name(all_vars)
    cherries={s for p in parts for s in (p,all_vars-p) if len(s)==2}
    assert len(cherries)==2
    first,last=sorted(map(name,cherries))
    middle=name(all_vars-frozenset(first+last))
    return 1,first+'|'+middle+'|'+last

def expand(stress,trace_only=False):
    answer=Counter()
    def add(coef,*factors):
        labels=[]
        for number,label in factors:
            coef*=number
            if label: labels.append(label)
        answer[' '.join(sorted(labels))]+=coef
    def gap(t,b,c,d,e):
        add(t,pair(mul(b,d),mul(c,e)))
        add(-t,pair(mul(b,e),mul(c,d)))
    def H(t,b,c,d,e):
        gap(t,b,c,d,e)
        add(t,pair(mul(b,c),mul(d,e)))
    def G(t,b,c,d,e):
        H(t,b,c,d,e)
        add(t,pair(mul(b,d),mul(c,e)))
        add(t,pair(b,d),pair(c,e))
        add(t,pair(b,e),pair(c,d))
    def J0(t,b,a,c,d,e):
        # 104 times the part of J_b without the primary-primary block
        add(156*t,pair(mul(a,c),mul(b,mul(d,e))))
        gap(52*t,a,c,b,mul(d,e))
        gap(52*t,b,mul(a,c),d,e)
    def trace(t,i,j,k,l,m):
        # Minus 104 times the remaining block of J_k(i,j;l,m)
        if not i or not j or not l or not m: return
        if not k:
            gap(-156*t,i,j,l,m)
            return
        for sign,a,b,d,e in [(1,i,j,l,m),(-1,j,i,l,m),(-1,i,j,m,l),(1,j,i,m,l)]:
            v=[a,b,k,d,e]
            for _ in range(5):
                a,b,c,d,e=v
                add(t*sign*30,pair(mul(mul(a,b),c),mul(d,e)))
                add(t*sign*4,pair(mul(mul(a,d),c),mul(b,e)))
                add(-t*sign*22,pair(mul(mul(a,e),c),mul(b,d)))
                v=v[1:]+v[:1]
            for r,s in combinations(range(5),2):
                a,b,c=[v[q] for q in range(5) if q not in (r,s)]
                add(8*t*sign,pair(v[r],v[s]),pair(a,mul(b,c)))
    def residual(s,a,b,c,d,e):
        t=104*s
        if not trace_only:
            G(t,b,mul(a,c),d,e)
            G(t,mul(a,b),c,d,e)
            J0(-s,b,a,c,d,e)
            H(-t,b,c,d,mul(a,e))
            H(t,b,c,mul(a,d),e)
            H(t,a,c,d,mul(b,e))
            H(-t,a,c,mul(b,d),e)
        trace(s,a,c,b,d,e)
    a,b,c,d,e=['' if x in stress else x for x in 'abcde']
    residual(1,a,b,c,d,e)
    residual(-1,a,d,e,b,c)
    return {k:v for k,v in answer.items() if v}

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for labels in ['','a','b','c','d','e']:
        print('unit slots',labels or 'none', 'correction/52',
              {k:v//52 for k,v in sorted(expand(labels,True).items())})
    for j in range(6):
        for labels in combinations('abcde',j):
            assert expand(labels)=={},(labels,expand(labels))
    print('All 32 primary and unit cases passed.')
