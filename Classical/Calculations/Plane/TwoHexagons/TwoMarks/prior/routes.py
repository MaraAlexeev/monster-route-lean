# AI-generated · Original model unverified · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra
# SPDX-License-Identifier: Apache-2.0
"""Deterministic short paths for the Dec 26 geometry. Python 3.10+. import appd from dec26-overlaps."""
import contextlib,io,random
with contextlib.redirect_stdout(io.StringIO()):
    from appd import bits,octads,O,charts,through,move,negate,ray,roots,sextets,code
from itertools import combinations
from collections import Counter
def blocks(t):
    return (t, *sorted(through[t]))
def mask(T):return sum(1<<i for i in T)
def bits4(H):return mask(bits(H)[:4])
def flip(H):
    A=bits4(H)
    assert A^H in through[A]
    return [blocks(A),blocks(A^H)]
def strange(A):return next(H for H in octads if (H&A).bit_count()%2)
def run(R,path):
    for B in path:R=[move(x,B) for x in R]
    return R
def supp(r):return mask(i for i,v in enumerate(r) if v)
def check(tri):
    a,b,c=tri
    assert all(sum(t*t for t in x)==32 for x in tri)
    assert any(ray(tuple(i+s*j for i,j in zip(a,b)))==ray(c) for s in [-1,1])
def make_swap(N):
    shared=O&N; A=O^shared; B=N^shared
    assert shared.bit_count()==4
    for I in combinations(bits(A),2):
        for J in combinations(bits(B),2):
            t=mask((*I,*J)); t1=A^B^t
            if t1 not in through[t]: continue
            S=blocks(t)
            blanks=mask(i for j in S if j&shared for i in bits(j))
            for H in octads:
                if H&blanks:continue
                if all((H&v).bit_count()==1 for v in (t&A,t&B,t1&A,t1&B)):
                    path=[S,*flip(H),S]
                    rows=run([tuple(int(i==j)*4 for i in range(24)) for j in bits(N)],path)
                    assert {supp(r) for r in rows}=={1<<j for j in bits(O)}
                    return path
    raise AssertionError('swap')
neighbors={N:make_swap(N) for N in octads if (N&O).bit_count()==4}
assert len(neighbors)==280
routes={}
for P in map(mask,combinations(range(24),3)):
    if P&O==P:routes[P]=[];continue
    options=[w for N,w in neighbors.items() if P&N==P]
    assert len(options)==(2,7,15)[(P&O).bit_count()]
    routes[P]=options[0]
print('Verified 280 four-move swaps and routes for all 2,024 coordinate triples.')
def collapse(tri):
    check(tri)
    path=[];R=tri
    odd=[x for x in R if x[0]&1]
    if odd:
        assert len(odd)==2
        e,=[x for x in R if not x[0]&1]
        A=bits4(((1<<24)-1)^supp(e))
        if not sum(odd[0][i] for i in bits(A))%4:path+=flip(strange(A))
        path+=[blocks(A)]
        R=run(R,path)
        assert all(not x[0]&1 for x in R)
    rows=[r for r in R if max(map(abs,r))==2]
    if rows:
        if len(rows)==2:
            A=supp(next(r for r in R if max(map(abs,r))==4))
            A|=mask(bits(supp(rows[0])^A)[:2])
        else:
            assert len(rows)==3
            A=supp(rows[0])&supp(rows[1])
        W=[]
        if sum(rows[0][i]<0 for i in bits(A))%2==0:W+=flip(strange(A))
        W+=[blocks(A)]
        path+=W
        R=run(R,W)
    assert all(max(map(abs,r))==4 for r in R)
    path+=routes[supp(R[0])|supp(R[1])|supp(R[2])]
    final=run(tri,path)
    check(final)
    assert all(supp(r)&O==supp(r) for r in final)
    assert len(path)<=10
    return path
rng=random.Random(113)
choices=sorted(sextets)
def gen():
    i,j,k=rng.sample(range(24),3)
    v=[tuple(int(x==i)*4-int(x==j)*4 for x in range(24)) for i,j in ((i,j),(i,k),(j,k))]
    for s in range(rng.randrange(9)):
        v=run(v,[rng.choice(choices)])
    return v
hist=Counter()
for trial in range(4000):
    tri=gen()
    hist[tuple(sorted(max(map(abs,r)) for r in tri)),len(collapse(tri))]+=1
print('Shortener, 4,000 samples with fixed seed across all five shapes:', sorted(hist.items()))
