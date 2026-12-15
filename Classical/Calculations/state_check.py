# SPDX-License-Identifier: Apache-2.0
"""Verify the finite steps of StateCheck.md. Standard Python 3.9+, no data files."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from math import comb

pop = getattr(int, "bit_count", lambda n: bin(n).count("1"))
p = 101
W = range(8, 33, 4)
full = (0, *W, 40)


def base_code():
    a = 0x98f
    basis = [(1 << j) | ((((a << j) | (a >> (20-j))) & 0xfffff) << 20)
             for j in range(20)]
    assert all(pop(v) == 8 for v in basis)
    assert all(pop(v & w) % 2 == 0 for v in basis for w in basis)
    words = [0]
    for v in basis:
        words += [x ^ v for x in words]
    return words


def moments(O, dodecads, rank):
    """Sum powers of nonzero singular values squared, using the four output blocks."""
    def bits(v):
        return [i for i in range(40) if (v >> i) & 1]

    incidence = Counter(t for o in O for t in combinations(bits(o),3))
    # Zero momentum, then the one distinguished direction on each signed pair line.
    eig = Counter({42: 780+1560})
    for t in combinations(range(40),3):
        eig[6+4*incidence[t]] += 6
    for mu in dodecads.values():
        eig[mu] += 1024
    inside = [0]*4
    for o in O:
        idx = bits(o)
        nbr = [v for v in O if pop(o & v)==4]
        for k in range(40):
            if k not in idx:
                d = sum((v >> k) & 1 for v in nbr)
                assert d % 2 == 0
                eig[4+d] += 64 + 128
        # Four times the inside matrix, extended by the eigenvalue 40 on constants.
        h = [[sum((2*((v >> i)&1)-1)*(2*((v >> j)&1)-1) for v in nbr)
              +40*(i == j) for j in idx] for i in idx]
        assert all(sum(row)==40 for row in h)
        power = [[int(i==j) for i in range(8)] for j in range(8)]
        for j in range(4):
            inside[j] += 64*(sum(power[i][i] for i in range(8)) - 40**j)//4**j
            power = [[sum(power[r][q]*h[q][s] for q in range(8))
                      for s in range(8)] for r in range(8)]
    sums = [inside[j]+sum(m*k**j for k,m in eig.items()) for j in range(4)]
    assert sums[0] == rank - 20620
    print("rank and first three traces", sums)
    return sums


def code_data(words, x):
    assert pop(x) == 8 and x not in words
    kernel = [v for v in words if pop(v & x) % 2 == 0]
    assert len(kernel) == 1 << 19
    C = kernel + [v ^ x for v in kernel]
    hist = Counter(pop(v) for v in C)
    assert tuple(sorted(hist)) == full
    print(hex(x), "weight counts", [hist[k] for k in full])
    O = [v for v in C if pop(v) == 8]
    assert len(O) == 285
    pairs = Counter(pop(u & v) for u, v in combinations(O, 2))
    dodecads = Counter(u ^ v for u, v in combinations(O, 2) if pop(u & v) == 2)
    mult = Counter(dodecads.values())
    print("pair intersections", sorted(pairs.items()))
    print("dodecad multiplicity", sorted(mult.items()))
    rank = 40**2 + 40*19800 + 285*32*128 + 1024*len(dodecads)
    print("distinct dodecads", len(dodecads), "product rank", rank,
          "alternating rank", rank-20620)
    triples = Counter()
    rows = [[pop(a & b) for b in O] for a in O]
    for i, a in enumerate(O):
        for j in range(i):
            ab = a & O[j]
            for k in range(j):
                key = tuple(sorted((rows[i][j], rows[j][k], rows[i][k]))) + (pop(ab & O[k]),)
                triples[key] += 1
    assert sum(triples.values()) == comb(285, 3)
    return hist, pairs, triples, rank, moments(O, dodecads, rank)


class Equations:
    """Sparse row echelon elimination modulo p. Only the homogeneous system matters."""
    def __init__(self):
        self.pivots = {}

    def add(self, row):
        r = {i: a % p for i, a in row.items() if a % p}
        while r:
            k = min(r)
            if k not in self.pivots:
                inv = pow(r[k], -1, p)
                self.pivots[k] = {i: v*inv % p for i, v in r.items()}
                return
            f = r[k]
            for i, v in self.pivots[k].items():
                z = (r.get(i, 0) - f*v) % p
                if z:
                    r[i] = z
                else:
                    r.pop(i, None)

    def rank(self):
        return len(self.pivots)


def pair_rep(a, b, c):
    return min(tuple(sorted((40-a if i else a, 40-b if j else b, 40-c if i^j else c)))
               for i, j in product([0, 1], repeat=2))


def pairs_equal():
    data = [(a, b, c) for a, b, c in product(full, repeat=3)
            if abs(a-b) <= c <= a+b and a+b+c <= 80]
    reps = sorted({pair_rep(*t) for t in data})
    eq = Equations()
    for a in full:
        for i in range(7):
            for j in range(7-i):
                r = Counter()
                for u, b, c in data:
                    if u == a:
                        k = (a+b-c)//2
                        r[reps.index(pair_rep(a, b, c))] += comb(k,i)*comb(b-k,j)
                eq.add(r)
    for i, t in enumerate(reps):
        if t[0] == 0 or t == (8, 8, 8):
            eq.add({i: 1})
    print("pair distribution rank", eq.rank(), "of", len(reps))
    assert eq.rank() == len(reps) == 28
    return [t for t in reps if t[0]]


def orbit(t):
    # Weight order x,y,x+y,z,x+z,y+z,x+y+z.
    queue, done = deque([t]), {t}
    while queue:
        a, b, c, d, e, f, g = queue.popleft()
        for s in [(b,a,c,d,f,e,g), (a,d,e,b,c,f,g), (c,b,a,d,g,f,e),
                  (40-a,b,40-c,d,40-e,f,40-g)]:
            if s not in done:
                done.add(s)
                queue.append(s)
    return done


def cells(a,b,c,d,e,f,g):
    # Counts in the four bins xy=11,10,01,00. First row counts only bits with z=1.
    i, j, k = (a+b-c)//2, (a+d-e)//2, (b+d-f)//2
    t = (a+b-c+d-e-f+g)//4
    return (t, j-t, k-t, d-j-k+t), (i, a-i, b-i, 40-a-b+i)


@lru_cache(None)
def kraw(i,j,n):
    return sum((-1)**r*comb(j,r)*comb(n-j,i-r) for r in range(i+1)) % p


def triples_equal(bases):
    # Any occurrence of weight 0 or 40 reduces to the preceding pair calculation.
    label, reps, data = {}, [], {}
    for u in bases:
        options = []
        for v in product(W,repeat=4):
            t = u+v
            hits, size = cells(*t)
            if any(j < 0 or j > n for j,n in zip(hits,size)):
                continue
            if t not in label:
                orb = orbit(t)
                assert not any(s in label for s in orb)
                for s in orb:
                    label[s] = len(reps)
                reps.append(min(orb))
            options.append((label[t],hits))
        data[u] = options, size
    eq = Equations()
    for u, (opts, size) in data.items():
        for js in product(*(range(min(7,s)+1) for s in size)):
            if sum(js)>7:
                continue
            r = Counter()
            for i,(a,b,c,d) in opts:
                r[i] += comb(a,js[0])*comb(b,js[1])*comb(c,js[2])*comb(d,js[3])
            eq.add(r)
    print("triple rank from projections", eq.rank(), "of", len(reps))
    for t,i in label.items():
        if t[0] == t[1] == t[3] == 8:
            eq.add({i:1})
    print("with octad triples", eq.rank())
    for u,(opts,size) in data.items():
        for k,(a,b,c,d) in opts:
            r = Counter({k:-(1<<20)})
            for i,(s,t,w,z) in opts:
                r[i] += (kraw(a,s,size[0])*kraw(b,t,size[1])*
                         kraw(c,w,size[2])*kraw(d,z,size[3]))
            eq.add(r)
        if eq.rank() == len(reps):
            break
    print("with split duality", eq.rank(), "of", len(reps))
    assert eq.rank() == len(reps) == 232


if __name__ == "__main__":
    words = base_code()
    left = code_data(words, 0xff)
    right = code_data(words, 0x3f9)
    assert left[:3] == right[:3]
    print("octad triples agree in", len(left[2]), "patterns")
    assert (left[3], right[3]) == (19551232,19627008)
    assert right[3] - left[3] == 75776
    assert left[4][1:3] == right[4][1:3]
    assert left[4][3] - right[4][3] == 98304
    triples_equal(pairs_equal())


def tolerances():
    from fractions import Fraction as Q
    A, d, gap = Q(13858,3), 196883, 3718
    q = (A+1798)/(3*A)
    assert q == Q(9626,20787)
    for m, k in [(2*Q(62868,131)/A,12), (Q(60),3732)]:
        threshold = gap**2*(1-q)*m*(2-m/d)/(3*282**2)
        assert k < threshold < k+1
        print("strict overlap threshold for", m, "is", round(float(threshold),7))


if __name__ == "__main__":
    tolerances()
