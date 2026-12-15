# SPDX-License-Identifier: Apache-2.0
"""Symbolic finite differences for Triangle.md, plus finite peak checks."""

from collections import Counter
from itertools import product


# Offsets in (i,j,k). B compares the two sides of the desired D.
B, E, F = (-1, 1, 0), (1, 0, -1), (0, 1, -1)
O = (0, 0, 0)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def diff(*directions):
    row = Counter({O: 1})
    for d in directions:
        for x, coeff in list(row.items()):
            row[plus(x, d)] -= coeff
    return {x: n for x, n in row.items() if n}


def binom2(t):
    return t * (t - 1) // 2


patterns = [
    # name, pair, direction applying inner D, other directions, sign
    ("J", (0, 1), B, (E, F), 1),
    ("U", (1, 2), F, (E, B), -1),
    ("V", (2, 0), E, (F, B), 1),
]


def symbolic():
    total = [0, 0, 0, 0]  # coefficients of i,j,k,1 in central contribution
    for name, (a, b), inner, rest, sign in patterns:
        assert diff(inner, *rest) == diff(B, E, F)
        assert inner[a] == -sign and inner[b] == sign
        # The inner D turns a double bracket into a product commutator
        # H_r = [(xy)_{p+r}, z_{sigma-p-r}], p the unshifted pair sum.
        terms = Counter()
        for offset, n in diff(*rest).items():
            terms[offset[a] + offset[b]] += sign * n
        assert sum(terms.values()) == 0
        # Write the combination in H_r - H_{r-1} by summing from the right.
        w = {r: sum(n for u, n in terms.items() if u >= r)
             for r in range(min(terms) + 1, max(terms) + 1)}
        assert sum(w.values()) == 0  # separate cancellation for each product
        # binom(p+r,2) = binom(p,2) + p*r + binom(r,2).
        slope = sum(n * r for r, n in w.items())
        const = sum(n * binom2(r) for r, n in w.items())
        assert slope == 1
        total[a] += slope
        total[b] += slope
        total[3] += const
        print(name, "product bracket coefficients", dict(sorted(terms.items())),
              "central coefficient = pair sum +", const)
    assert total == [2, 2, 2, 0]  # 2 sigma times delta_{sigma,0}
    print("Total coefficient of the central term =", total)


def available(h, source, m, n):
    """For D(m,n) check the four intermediate grades plus both ends."""
    peak = max(source - s for s in (0, m, n, m - 1, n + 1, m + n))
    assert (peak < h or
            (peak == h and ((m > 0 and n < 0) or (m <= 0 and n >= 0)))), (
                h, source, m, n, peak)


def check_peaks(h, i, j, k):
    g = h + i + j
    base = (i, j, k)
    for d in product((O, B), (O, E), (O, F)):
        shifts = plus(plus(d[0], d[1]), d[2])
        labels = plus(base, shifts)
        peak = g - sum(min(0, x) for x in labels)
        assert peak <= h - (d[1] != O or d[2] != O)
        assert peak < h or 0 not in labels
    for name, (a, b), inner, rest, sign in patterns:
        z = 3 - a - b
        weights = Counter()
        for d, coeff in diff(*rest).items():
            v = plus(base, d)
            m, n = v[a], v[b]
            weights[m + n] += coeff * sign
            if name == "J" and d == O:
                # The unshifted D(i,j) is the unknown. Its copy after c_k is lower.
                available(h, g - k, i, j)
                continue
            for source in (g, g - v[z]):
                available(h, source, m + (sign < 0), n - (sign < 0))
        for r in range(min(weights) + 1, max(weights) + 1):
            if sum(n for u, n in weights.items() if u >= r):
                available(h, g, r, i + j + k - r)


if __name__ == "__main__":
    symbolic()
    for h in range(3, 18):
        for s in range(1, h - 1):
            for r in range(2, h - s + 1):
                for t in range(1, h + 1):
                    check_peaks(h, -s, -r, t)
    print("All peaks through grade 17 passed, including both requested grade-seven cases.")
