# SPDX-License-Identifier: Apache-2.0
"""Exact charge-24 mixed trace calculation for ThirdTrace.md."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod, comb
from check_positivity import vacuum, ward


def partitions(n, largest):
    if n == 0:
        yield ()
    for k in range(min(n, largest), 1, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def casimir(k):
    basis = list(partitions(k, k))
    rows = []
    for p in basis:
        row = [vacuum(24, p[::-1] + tuple(-i for i in q)) for q in basis]
        rows.append(list(map(Q, row + [196883*ward(p)])))
    for i, row in enumerate(rows):
        pivot = row[i]
        assert pivot > 0
        rows[i] = [v/pivot for v in row]
        for j in range(len(rows)):
            if i != j:
                m = rows[j][i]
                rows[j] = [v-m*w for v, w in zip(rows[j], rows[i])]
    coeff = {p: row[-1] for p, row in zip(basis, rows)}
    # Restore the contribution from omega / sqrt(12).
    if k == 0:
        coeff[()] += 1
    if k == 2:
        coeff[(2,)] += Q(1, 6)
    if k >= 3:
        pair = (k-2, 2)
        coeff[pair] = coeff.get(pair, 0) + Q(1, 12)
    return coeff


WEIGHTS = (3, 2, 3)


@lru_cache(None)
def coefficient(word, exponents):
    if exponents[0] > -6:
        return 0
    if not word:
        assert sum(exponents) == -8
        result = 0
        for p in range(-5-exponents[0]):
            q = -6-exponents[0]-p
            r = exponents[2]-q
            if r >= 0:
                result += (p+1)*comb(q+3, 3)*(r+1)
        return result
    s = word[0]
    return sum(((s-1)*WEIGHTS[i]-v-s)
               * coefficient(word[1:], exponents[:i]+(v+s,)+exponents[i+1:])
               for i, v in enumerate(exponents))


def term(k):
    result = 0
    proj = casimir(k)
    for r in product(*(range(h+1) for h in WEIGHTS)):
        if sum(r) == 8-k:
            factor = prod((-1)**(h-j)*comb(h, j) for j, h in zip(r, WEIGHTS))
            exponents = tuple(j-2*h for j, h in zip(r, WEIGHTS))
            result += factor*sum(c*coefficient(w, exponents) for w, c in proj.items())
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    terms = [term(k) for k in range(9)]
    assert terms == [0, 0, 0, -98442, 686555, -1814952, 2316771, -1442696, 352868]
    assert sum(terms) == 104
    print("Origin factors by weight:", ", ".join(map(str, terms)))
    print("Multiplier of the ordered vacuum coefficient:", sum(terms))
