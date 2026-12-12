"""Exact controls for the two multiplication experiments. Standard Python only.

Coordinates have an implicit common factor 1/sqrt(8). The checks enumerate
all shortest vectors and test the block counts, not the VOA theorems.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Please enable Python assertions")

def golay():
    gen = sum(1 << j for j in (0,1,5,6,7,9,11))
    words = [0]
    for j in range(12):
        words.extend([w ^ (gen << j) for w in words])
    return [w | ((bin(w).count("1") % 2) << 23) for w in words]


def vec(data):
    return tuple(data.get(i, 0) for i in range(24))


def minimal(words):
    for i, j in combinations(range(24), 2):
        for s, t in product((-4, 4), repeat=2):
            yield vec({i:s, j:t})
    for w in words:
        if bin(w).count("1") == 8:
            cells = [i for i in range(24) if w >> i & 1]
            for mask in range(256):
                if not bin(mask).count("1") % 2:
                    yield vec({j: (-2 if mask >> i & 1 else 2)
                               for i, j in enumerate(cells)})
    for w in words:
        row = [-1 if w >> i & 1 else 1 for i in range(24)]
        for j in range(24):
            row[j] *= -3
            yield tuple(row)
            row[j] //= -3


def dot(u, v):
    a = sum(x*y for x,y in zip(u,v))
    assert a % 8 == 0
    return a//8


def sub(u,v):
    return tuple(x-y for x,y in zip(u,v))


words = golay()
assert Counter(bin(w).count("1") for w in words) == {0:1,8:759,12:2576,16:759,24:1}
short = set(minimal(words))
assert len(short) == 196560
alpha, beta = vec({0:4,1:4}), vec({2:4,3:4})
rho = vec({0:4,4:4})
octad = next(w for w in words if bin(w).count("1")==8 and w & 31 == 23)
gamma = vec({i:2 for i in range(24) if octad >> i & 1})
delta = sub(gamma,rho)
assert all(x in short for x in (alpha,beta,rho,gamma,delta,sub(gamma,alpha)))
assert dot(rho,delta)==-2 and dot(alpha,beta)==0
def labels(x):
    return dot(x,alpha),dot(x,beta)
assert list(map(labels,(rho,delta,gamma))) == [(2,0),(0,1),(2,1)]
print("Octad, zero-based indices", [i for i in range(24) if octad >> i & 1])
print("Nonzero product with incompatible signs", labels(rho),labels(delta),labels(gamma))
counts = Counter()
for x in short:
    k,l = labels(x)
    counts[abs(k),abs(l)] += 1
    if abs(k)==2:
        y = sub(x,alpha) if k==2 else tuple(a+b for a,b in zip(x,alpha))
        assert y in short and labels(y)==(-k,l)
assert counts[2,1]==counts[1,2]==4096 and counts[2,2]==176
print("Absolute inner-product counts",sorted(counts.items()))

# Frequencies of the skew map. A nonzero frequency counts real directions,
# so a rotating real plane contributes two. Use exact half-integers.
half = F(1,2)
good = {4:2*comb(13,2),half:24*4096}
bad = {4:2*comb(12,2)+2, 2:2*22+counts[2,2]//4,
       half:22*4096+2*2048+(counts[2,1]+counts[1,2])//2}
for label,spectrum in (("oscillator",good),("mixed",bad)):
    spectrum[0]=196884-sum(spectrum.values())
    assert spectrum[half]==98304
    assert sum(k*k*n for k,n in spectrum.items())==564*48
    assert 196884-2*spectrum[half]==276
    print(label, spectrum, "fourth moment", sum(k**4*n for k,n in spectrum.items()))
assert good[0]==98424 and bad[0]==98358
assert sum(n*(n-1)//2 for n in (12,12))==132
assert all(k*k*(4*k*k-1)*(k*k-16)==0 for k in good)
assert any(k*k*(4*k*k-1)*(k*k-16)!=0 for k in bad)
assert sum(k**4*n for k,n in good.items()) == 46080
assert sum(k**4*n for k,n in bad.items()) == 41856
assert 12*12 == 144 and 11*11+1 == 122

# R and S are matrix units in the tangent off-diagonal block. Products
# RS^t + SR^t and R^t S + S^t R are recorded by upper-triangle entries.
# Compute the actual rank over the rationals with sparse row reduction.
def product_rank(n):
    units = list(product(range(n), repeat=2))
    pivots = {}
    for (i,j),(k,l) in combinations(units,2):
        if j == l:
            pivots[0,i,k] = {(0,i,k):F(1)}
        if i == k:
            pivots[1,j,l] = {(1,j,l):F(1)}
    assert len(pivots)==n*(n-1)
    for i,j in units:
        row = {(0,i,i):F(2), (1,j,j):F(2)}
        while row:
            col = min(row)
            if col not in pivots:
                pivots[col] = {k:v/row[col] for k,v in row.items()}
                break
            weight = row[col]
            for k,v in pivots[col].items():
                row[k] = row.get(k,0)-weight*v
                if not row[k]:
                    del row[k]
    return len(pivots)


oscillator_rank = product_rank(12)
mixed_rank = product_rank(11) + 1
assert oscillator_rank == 155 and 144 + oscillator_rank + 1 == 300
assert mixed_rank == 132
print("Tangent product ranks", oscillator_rank, mixed_rank)

# The mixed grade-three trace and rank budget.
m,n=98579,98304
A=F(13858,3)
r3=21296876
r0=(F(m*n,3)-A*n/2)/282
assert r0==10649600
cap=1+m+r3-r0
assert cap==10745856
assert 21493760//2-cap==1024
assert 564*245<=138580<564*246
assert cap-245==10745611
assert 24**2+24*98280+16773120//2==cap
assert (2332800-5*544320+4*196560)//360==1104
print("Mixed rank floor",r0,"grade-three cap",cap,"conditional floor",cap-245)
