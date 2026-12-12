# SPDX-License-Identifier: Apache-2.0
"""Verify SignedSpectra.md with integer arithmetic and the standard library.

Run python3 -B Classical/AxisMoments/signed_spectra.py from the repository root.
The JSON supplies positive combinations to check. No optimizer is needed.
"""
import json
from functools import lru_cache
from math import comb, gcd
from pathlib import Path

CACHE = lru_cache(maxsize=None)
CERTS = json.loads(Path(__file__).with_name("signed_spectra.json").read_text())
MAX_GRADE = max([4] + [item["cutoff"] for item in CERTS.values()])
LIMIT = 2 * MAX_GRADE
ONE = (1,) + (0,) * LIMIT


def mul(a, b):
    return tuple(sum(a[j]*b[n-j] for j in range(n+1)) for n in range(LIMIT+1))


@CACHE
def power(a, k):
    assert k >= 0
    return ONE if not k else mul(a, power(a, k-1))


def double(a):
    """Substitution q -> q^2."""
    return tuple(a[n//2] if n % 2 == 0 else 0 for n in range(LIMIT+1))


def eisenstein(k, factor):
    return (1,) + tuple(factor * sum(d**(k-1) for d in range(1, n+1) if n % d == 0)
                        for n in range(1, LIMIT+1))


def partitions():
    p = list(ONE)
    for j in range(1, LIMIT+1):
        for n in range(j, LIMIT+1):
            p[n] += p[n-j]
    return tuple(p)


P = partitions()
E2, E4, E6 = eisenstein(2, -24), eisenstein(4, 240), eisenstein(6, -504)
A = tuple(2*x-y for x, y in zip(double(E2), E2))
C = tuple(16*x-y for x, y in zip(double(E4), E4))
CS = tuple(x-y for x, y in zip(E4, double(E4)))
assert A[:3] == (1, 24, 24) and C[:3] == (15, -240, 1680)
assert CS[:3] == (0, 240, 1920)


def labels(m):
    """Store integer H=24m(m+1)h, the partner label and character coefficients."""
    d = m*(m+1)
    table = {}
    for r in range(1, m):
        for s in range(1, r+1):
            k = (m+1)*r-m*s
            partner = abs((m+1)*(m-r)-m*s)
            # Rocha-Caridi numerator relative to the highest weight.
            # Both offsets are in (0, 2d), and 0 < k < d. For |l| >= B+2
            # the shift exceeds B, where B = MAX_GRADE.
            num = [0] * (LIMIT+1)
            for ell in range(-MAX_GRADE-1, MAX_GRADE+2):
                for offset, sign in [(k, 1), (k+2*m*s, -1)]:
                    j, rest = divmod((2*d*ell+offset)**2-k*k, 4*d)
                    assert rest == 0 and j >= 0
                    if j <= MAX_GRADE:
                        num[j] += sign
            coeffs = mul(num, P)[:MAX_GRADE+1]
            assert coeffs[0] == 1 and min(coeffs) >= 0
            table[k] = (6*(k*k-1), partner, coeffs)
    assert len(table) == m*(m-1)//2
    for k, (h, partner, _) in table.items():
        assert table[partner][1] == k and (table[partner][0]-h) % (12*d) == 0
    return table


def states(m, cutoff):
    """One column for each top. Its two expansions can start in different grades."""
    assert 2 <= cutoff <= MAX_GRADE
    data = labels(m)
    D = 24*m*(m+1)

    def expand(twice_start, label):
        H, _, coeffs = data[label]
        return [(twice_start+2*j, H+D*j, mult)
                for j, mult in enumerate(coeffs)
                if mult and twice_start+2*j <= 2*cutoff]

    cols = {}
    for k, (H, partner, _) in data.items():
        shift = 2*(data[partner][0]-H)//D
        for n in range(cutoff+max(0, -shift)//2+1):
            if n == 1 or H > D*n or (n == 2 and H > D):
                continue
            ordinary = expand(2*n, k)
            swapped = expand(2*n+shift, partner)
            assert 2*n+shift >= 0 and (ordinary or swapped)
            cols[n, k] = (ordinary, swapped, 1 if k % 2 else -1)
    # Sort by decreasing complementary energy, with the vacuum last.
    keys = sorted(cols, key=lambda p: (D*p[0]-data[p[1]][0], p), reverse=True)
    assert keys[-1] == (0, 1)
    return keys, [cols[key] for key in keys]


def equations(m, cutoff, columns):
    d = m*(m+1)
    D, shift = 24*d, d-6

    @CACHE
    def derivative(t, twice_n, H):
        # Multiply the order-t polynomial by D^t.
        if t == 0:
            return 1
        if t == 1:
            return H-(shift//2)*twice_n
        x, y = H-shift, (D//2)*(twice_n-2)-H+shift
        return sum((-1)**j * comb(t-1, j) * comb(t-1, j-1) * x**j * y**(t-j)
                   for j in range(1, t))

    def coeff(t, series, col, b, step):
        return sum(series[(2*b-n)//step]*count*derivative(t, n, H)
                   for n, H, count in col if n <= 2*b)

    for b in range(2, cutoff+1):
        den = power(P, 24*(b-1))
        for t in range(6*(b-1)+2):
            k = 6*(b-1)+1-t
            v = k % 2
            if k < 3*v:
                continue
            base = mul(den, mul(power(E4, (k-3*v)//2), power(E6, v)))
            yield [coeff(t, base, left, b, 2) for left, _, _ in columns]

    b = cutoff
    den = power(P, 24*(b-1))
    for t in range(6*(b-1)+2):
        k = 6*(b-1)+1-t
        for i in range(min(2*b, k//2)+1):
            j = k-2*i
            at_inf = mul(den, mul(power(A, j), power(C, i)))
            at_zero = mul(double(den), mul(power(A, j), power(CS, i)))
            yield [(-2)**j * sign * coeff(t, at_inf, left, b, 2)
                   + 2 * coeff(t, at_zero, right, b, 1)
                   for left, right, sign in columns]


def primitive(row):
    row = {k: x for k, x in row.items() if x}
    g = gcd(*row.values())
    return {k: x//g for k, x in row.items()}


def remainder(row, basis):
    row = primitive(row)
    while row:
        k = min(row)
        if k not in basis:
            break
        pivot = basis[k]
        a, b = row[k], pivot[k]
        g = gcd(a, b)
        row = {i: x*(b//g) for i, x in row.items()}
        for i, x in pivot.items():
            row[i] = row.get(i, 0)-x*(a//g)
        row = primitive(row)
    return row


def ordinary_control():
    """The m=6 spectrum in the note passes all seven ordinary grade-two tests."""
    keys, cols = states(6, 2)
    low = sorted(k for n, k in keys if n == 2)
    assert low == [1, 2, 3, 4, 5, 8, 9, 10, 11]
    counts = [39456, 10854, 74358, 59820, 1938, 5044, 4374, 58, 980]
    counts[0] += 1  # Restore the complementary stress, an intrinsic top at zero.
    x = {(2, k): n for k, n in zip(low, counts)}
    x[0, 1] = 1
    residuals = [sum(v*x.get(key, 0) for key, v in zip(keys, row))
                 for row in equations(6, 2, cols)]
    assert residuals[:7] == [0]*7 and any(residuals[7:])


def check(m, certificate=None):
    b = certificate["cutoff"] if certificate else 4
    keys, columns = states(m, b)
    basis = {}
    for count, row in enumerate(equations(m, b, columns), 1):
        rem = remainder(dict(enumerate(row)), basis)
        if rem:
            basis[min(rem)] = rem
    last = len(keys)-1
    assert last not in basis
    print(f"m={m} cutoff={b} variables={last} rows={count} rank={len(basis)}", end=" ")
    if certificate:
        assert (last, last-len(basis)) == (certificate["variables"], certificate["free"])
        terms = certificate["terms"]
        weights = {(n, k): v for n, k, v in terms}
        assert len(weights) == len(terms) and (0, 1) in weights
        assert all(type(v) is int and v > 0 for v in weights.values())
        claim = {keys.index(pair): v for pair, v in weights.items()}
        assert not remainder(claim, basis)
        print(f"positive relation verified ({len(terms)-1} terms plus vacuum)")
    else:
        # Positive controls. Solve uniquely with vacuum coefficient 1.
        assert len(basis) == last
        x = {last: 1}
        for k in reversed(range(last)):
            row = basis[k]
            x[k], r = divmod(-sum(v*x[i] for i, v in row.items() if i != k), row[k])
            assert r == 0 and x[k] >= 0
        grade2 = {k: x[i] for i, (n, k) in enumerate(keys) if n == 2 and x[i]}
        expected = {3: {1: 96256, 2: 96256, 5: 4371},
                    5: {1: 57478, 3: 129168, 7: 8671, 9: 1566}}
        assert grade2 == expected[m]
        print("nonnegative integral control verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ordinary_control()
    check(3)
    check(5)
    assert sorted(map(int, CERTS)) == list(range(6, 15))
    for index, item in CERTS.items():
        check(int(index), item)
