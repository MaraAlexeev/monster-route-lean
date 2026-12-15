# SPDX-License-Identifier: Apache-2.0
"""Read the five saved order tables, then run two small independent controls.

Run python3 -B incidence.py. Optional --direct uses mmgroup for 13 products.
"""
from itertools import combinations, product
from pathlib import Path
from sys import argv, path
folder=Path(__file__).resolve().parent
D=range(13)
C={1,3,9}
def coset(a): return {a*x%13 for x in C}
def make_cube():
    o={}
    for a in (0,1,2,4,7):
        T=[list(map(int,r.split())) for r in (folder/f'sensitivity-{a}.txt').read_text().splitlines()]
        assert len(T)==13 and all(len(r)==13 for r in T)
        for i,j,k in product(D,D,C):
            t=(a*k%13,i*k%13,j*k%13)
            assert o.setdefault(t,T[i][j])==T[i][j]
    assert len(o)==13**3
    assert all(v==o[i,j,a] for (a,i,j),v in o.items())
    return o

def support():
    o=make_cube()
    orders=set(o.values())
    primes=[p for p in range(2,max(orders)+1) if all(p%d for d in range(2,p)) and any(n%p==0 for n in orders)]
    arms={p:{a for (a,i,j),n in o.items() if n%p==0} for p in primes}
    pairs=[(p,q) for p,q in combinations(primes,2) if len(arms[p]&arms[q])==3]
    assert pairs==[(29,41)]
    assert arms[29]==set(D)-{0}-coset(-1)
    assert arms[41]=={0}|C|coset(-1)
    print('29, 41 supports',sorted(arms[29]),sorted(arms[41]))
    print('three-element intersection pairs',pairs)
    assert all({(x-y)%13 for x,y in product({0}|coset(a),repeat=2) if x!=y}==set(range(1,13)) for a in range(1,13))

def M(*rows):return tuple(tuple(z%3 for z in r) for r in rows)
I=M([1,0,0],[0,1,0],[0,0,1])
def mul(A,B):
    return M(*[[sum(x*y for x,y in zip(r,s)) for s in zip(*B)] for r in A])
def power(A,n):
    t=I
    for _ in range(n):t=mul(t,A)
    return t
def order(A):return next(n for n in range(1,14) if power(A,n)==I)
def plane():
    # Column coordinates on 1, xi, xi^2 with xi^3=xi+1.
    U=M([0,0,1],[1,0,1],[0,1,0])
    H=M([1,1,1],[0,1,2],[0,0,1])
    T=M([1,0,1],[0,1,0],[0,0,1])
    X=mul(H,T)
    assert mul(H,U)==mul(power(U,3),H)
    assert mul(H,X)==mul(X,H)
    assert (order(H),order(X),order(U))==(3,3,13)
    line={a for a in D if power(U,a)[2][0]==0}
    words=[order(mul(power(U,a),X)) for a in D]
    assert line==C|{0} and {a for a in D if words[a]==max(words)}==C
    print('plane one-step orders',words)
    seen={I}
    stack=[I]
    while stack:
        t=stack.pop()
        for g in (U,X):
            u=mul(t,g)
            if u not in seen:
                seen.add(u)
                stack.append(u)
    assert len(seen)==5616
    print('plane group size',len(seen))

def direct():
    path.insert(0,str(folder))
    from crayon import SEED
    from mmgroup import MM
    U=MM(SEED)
    X=MM("t",1)
    H=MM("p",43549632)
    assert U**H==U**3 and X**H==X and H**3==MM()
    words=[(U**a*X).order() for a in D]
    assert {a for a in D if words[a]%7==0}==C
    assert {a for a in D if words[a]==max(words)}==C
    print('monster one-step orders',words)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    support()
    plane()
    if '--direct' in argv:direct()
