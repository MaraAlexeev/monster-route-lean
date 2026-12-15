# SPDX-License-Identifier: Apache-2.0
"""Independent finite checks for MixedSplit.md. Python >= 3.9, no packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

@lru_cache(None)
def parts(n, m=None):
    if not n:
        return ((),)
    return tuple((j,)+a for j in range(1,min(n,m or n)+1)
                 for a in parts(n-j,j))

def norm(key):
    return prod((2*i)**j * factorial(j) for i,j in Counter(key).items())

def add(a, b):
    return tuple(sorted(a+b, reverse=True))

def current(p, sign, mode):
    """Coefficient of z^(-mode-1) in a single root field on beta(-p)|0>."""
    result = Counter()
    for mask in range(1 << len(p)):
        retained = tuple(t for j,t in enumerate(p) if (mask >> j)&1)
        nr = len(p)-len(retained)
        for a in parts(sum(p)-sum(retained)-mode-1):
            den = prod(i**j * factorial(j) for i,j in Counter(a).items())
            result[add(retained,a)] += Q((-2*sign)**nr*sign**len(a),den)
    return {a:x for a,x in result.items() if x}

def dot(a,b):
    return sum(x*b.get(k,0)*norm(k) for k,x in a.items())

def rank(rows):
    """Exact sparse rational elimination. Rows are dictionaries."""
    basis = {}
    for a in rows:
        a = a.copy()
        while a:
            k = min(a)
            if k not in basis:
                basis[k]={j:Q(x,a[k]) for j,x in a.items()}
                break
            factor = a[k]
            for j,x in basis[k].items():
                a[j]=a.get(j,0)-x*factor
                if not a[j]:
                    del a[j]
    return len(basis)

def check_current(n):
    # Both orientations. Check every matrix coefficient, including odd parity.
    table = {(p,s,m):current(p,s,m) for p in parts(n)
             for s in (-1,1) for m in range(n)}
    rr=rank(table[p,1,0] for p in parts(n))
    assert rr == len(parts(n-1))
    assert sum(Q(1,prod(i**j*factorial(j) for i,j in Counter(a).items()))**2
               * norm(a) for a in parts(n-1)) == n
    for p,q in combinations_with_replacement(parts(n),2):
        sums = [sum(dot(table[p,s,m],table[q,s,m]) for s in (-1,1))
                for m in range(n)]
        target = 4*n*norm(p) if p==q else 0
        assert sums[0]+2*sum(sums[1:]) == target
        # One root-pair contribution. In the 24-vector frame each side
        # has two ON bases, so this contribution costs n/4 per basis.
        assert Q(target,16)-Q(sum(sums[1:]),8)==Q(sums[0],16)
    return len(parts(n))-rr

def rotated_monomial(p,q):
    # Simultaneously reexpress a monomial of a two-boson Fock space in
    # the 3-4-5 rotated frame. Its angle is irrational in units of pi.
    a={((),()):1}
    for inp,c,d in ((p,3,4),(q,-4,3)):
        for i in inp:
            b=Counter()
            for (r,s),x in a.items():
                b[add(r,(i,)),s]+=c*x
                b[r,add(s,(i,))]+=d*x
            a=b
    return {k:Q(x,5**(len(p)+len(q))) for k,x in a.items() if x}

def check_two_bases(n):
    def test(p,q):
        out=Counter()
        for kind,terms in enumerate(({(p,q):1},rotated_monomial(p,q))):
            for (r,s),val in terms.items():
                for new,x in current(r,1,0).items():
                    out[kind,0,new,s]+=val*x
                for new,x in current(s,1,0).items():
                    out[kind,1,r,new]+=val*x
        return {k:x for k,x in out.items() if x}
    space = [(p,q) for k in range(n+1) for p in parts(k) for q in parts(n-k)]
    kernel=len(space)-rank(test(p,q) for p,q in space)
    assert kernel==len(parts(n))-len(parts(n-1))
    return kernel

def blocks(X,Y):
    # D(X)D(Y)+D(Y)D(X) for off-diagonal blocks, stored sparsely.
    z=Counter()
    for (i,j),x in X.items():
        for (k,l),y in Y.items():
            if j==l:
                z[0,i,k]+=x*y
                z[0,k,i]+=x*y
            if i==k:
                z[1,j,l]+=x*y
                z[1,l,j]+=x*y
    return {a:x for a,x in z.items() if x}

def check_limit():
    # Limit of the constraints in the proof with U approaching I along a path.
    vectors=[{(i,j):1,(j,i):sign} for i,j in combinations(range(12),2)
             for sign in (-1,1) if sign==-1 or j!=i+1]
    assert rank(vectors)==121
    r = rank(blocks(x,y) for x,y in combinations_with_replacement(vectors,2))
    assert r==155
    print('Matrix directions',len(vectors),'total tangent',len(vectors)+1,
          'tangent product rank',r)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    print('Rank-one Gram identities, root creation norms and screening kernel by grade 1–10')
    print([check_current(n) for n in range(1,11)])
    print('Joint kernel in dimension two, two bases, grades 1–8')
    print([check_two_bases(n) for n in range(1,9)])
    check_limit()
