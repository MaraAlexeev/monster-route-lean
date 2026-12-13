"""Exact rank estimates and finite pair counts. Run with assertions enabled."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import ceil


def estimates():
    d, a = 196883, Q(13858, 3)
    c, h = (a + Q(7, 3)) / d, (899 + Q(7, 3)) / a
    assert (c, h) == (Q(5, 213), Q(8, 41))
    assert 100*c > Q(7, 3) and 100*h > 1
    assert Q(7, 3)/c == Q(497, 5)
    assert 2*Q(496, 3)-116 == Q(644, 3)
    assert 2*Q(965, 9)+Q(40, 3) == Q(2050, 9)
    for low, high, t, lower in ((2, 5, Q(155, 3), 1885),
                                (6, 15, 13, 7000), (16, 99, 1, 48000)):
        if low >= 6:
            assert low*h > 1 and low*(c+h*t) > Q(7, 3) + t
        bound = a*a / (Q(644, 3)*t + Q(2050, 9))
        assert bound > lower > 4*99*(high-1)
        print("Multiplicity", low, "to", high, "rank at least", ceil(bound))
    assert d*(3*d-1) == 116288550184
    assert d*d == 38762915689 and 2*d == 393766
    assert ceil(Q(16*d, 6)) == 525022


def count(p, scales, expected):
    # Orthogonal direct sum of three one-dimensional products with
    # multiplication constants given by scales. Coordinate lines are
    # minimal ideals, so distinct squared scales forbid all permutations.
    vectors = list(product(range(p), repeat=3))
    def dot(x, y):
        return sum(i*j for i, j in zip(x, y)) % p

    def mul(x, y):
        return tuple(c*i*j % p for c, i, j in zip(scales, x, y))

    def words(x, y):
        z = mul(y, y)
        w = mul(x, z)
        return z, w, mul(x, w)

    def gram(v):
        return tuple(dot(i, j) for i, j in combinations_with_replacement(v, 2))

    def cubic(v):
        return tuple(dot(mul(i, j), k)
                     for i, j, k in combinations_with_replacement(v, 3))

    def anchors(x, y, v):
        return tuple(dot(z, i) for z in (x, y) for i in v)

    x0 = tuple(i*pow(a, -1, p) % p for i, a in enumerate(scales))
    y0 = (1, 1, 1)
    v0 = words(x0, y0)
    # Vandermonde on distinct values 0,1,2 with nonzero row factors.
    assert len({tuple(dot(i, z) for i in v0) for z in vectors}) == p**3
    G, C, B = gram(v0), cubic(v0), anchors(x0, y0, v0)
    raw = exact = indicator_sum = 0
    for x, y in product(vectors, repeat=2):
        v = words(x, y)
        if gram(v) != G or cubic(v) != C:
            continue  # Indicator contains a zero factor.
        raw += 1
        b = anchors(x, y, v)
        exact += b == B
        delta = 1
        for z, target in zip(b, B):
            delta = delta*(1-pow(z-target, p-1, p)) % p
        indicator_sum = (indicator_sum+delta) % p
    assert exact == expected and indicator_sum == expected % p
    assert raw >= 2*exact
    print("Field", p, "scales", scales, "without anchors", raw,
          "actual", exact, "field sum", indicator_sum)


def linear_tests():
    """Compare the two-layer criterion with the entire commutant for small chains."""
    from math import comb
    from random import Random
    rng = Random(19)
    for prime, m in ((47, 4189), (59, 3337), (71, 2773)):
        assert 196883 == prime*m
        assert comb(m+2, 3) > m*(196883-m)
    assert comb(3339, 3) == 6198801189 and 3337*(196883-3337) == 645863002
    assert 59**2-1 == 3480
    for p in (3, 5):
        def rank(rows):
            pivots = {}
            for row in rows:
                for j in range(len(row)):
                    if row[j] % p:
                        if j in pivots:
                            row = [(x-row[j]*y) % p for x, y in zip(row, pivots[j])]
                        else:
                            a = pow(row[j], -1, p)
                            pivots[j] = [a*x % p for x in row]
                            break
            return len(pivots)

        def equations(matrices):
            n = len(matrices[0])
            for a in matrices:
                for i, j in product(range(n), repeat=2):
                    r = [0]*(n*n)
                    for k in range(n):
                        r[k*n+j] += a[i][k]
                        r[i*n+k] -= a[k][j]
                    yield r

        def chain(layers):
            return [[layers[i//2-j//2][i % 2][j % 2] if i//2 >= j//2 else 0
                     for j in range(2*p)] for i in range(2*p)]

        def matrix():
            return [[rng.randrange(p) for _ in range(2)] for _ in range(2)]

        counts = Counter()
        for iteration in range(24):
            # Test both failure modes as well as arbitrary coefficient layers.
            family = [[matrix() for _ in range(p)] for _ in range(2)]
            if iteration % 4 == 0:
                family[1][0] = family[0][0]
            if iteration % 4 == 1:
                for values in family:
                    values[1] = [[0, 0], [0, 0]]
            coeffs = list(equations([a[0] for a in family]))
            rhs = [x for a in family for row in a[1] for x in row]
            r = rank(coeffs)
            augmented = rank([a+[b] for a, b in zip(coeffs, rhs)])
            direct = (2*p)**2 - rank(equations([chain(a) for a in family]))
            assert direct >= p
            assert (direct == p) == (r == 3 and augmented > r)
            counts["extra" if r < 3 else "split" if augmented == r else "minimal"] += 1
        assert all(counts[key] for key in ("extra", "split", "minimal"))
        print("Two-layer tests at", p, dict(counts))

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    estimates()
    count(3, (1, 1, 1), 6)
    count(7, (1, 1, 1), 6)
    count(7, (1, 2, 3), 1)
    linear_tests()
