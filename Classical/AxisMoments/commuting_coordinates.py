# SPDX-License-Identifier: Apache-2.0
"""Exact checks for RecoverCoordinates.md. Python 3.8+, standard library.

This tests the code model and compressed binary experiment. It never
materializes the 2^35 by 2^35 commuting table.
"""
from collections import Counter
from itertools import combinations
from random import Random

from square_zero import extend, weight


def binary_rank(rows):
    pivots = {}
    for entry in rows:
        while entry:
            top = entry.bit_length()
            if top not in pivots:
                pivots[top] = entry
                break
            entry ^= pivots[top]
    return len(pivots)


def span(basis):
    terms = [0]
    for word in basis:
        terms += [w ^ word for w in terms]
    return terms


def ranks(basis):
    """All contraction ranks from the trilinear form. No weight lookup."""
    matrices = [[0]*len(basis)]
    for x in basis:
        ax = [sum(((weight(x & y & z) % 2) << i)
                  for i, z in enumerate(basis)) for y in basis]
        matrices += [[a ^ b for a, b in zip(row, ax)] for row in matrices]
    return [binary_rank(rows) for rows in matrices]


def dual_signatures(labels, d):
    """One row per linear functional. Labels are in binary message space."""
    return span([sum(((b >> j) & 1) << i for i, b in enumerate(labels))
                 for j in range(d)])


def recover(records):
    """Input only the shuffled, distinct noncommuting signatures."""
    shortest = min(weight(s) for s in records if s)
    length = max(s.bit_length() for s in records)
    selected = [s for s in records if weight(s) == shortest]
    adj = [{j for j, t in enumerate(selected) if weight(s ^ t) == shortest}
           for s in selected]
    n = len(adj[0])//2 + 2
    assert len(adj) == n*(n-1)//2
    assert {len(a) for a in adj} == {2*n-4}
    stars = set()
    for i, nbrs in enumerate(adj):
        for j in nbrs:
            if j < i:
                continue
            common = nbrs & adj[j]
            # Isolate the triangle edge, keep the remaining common neighbors.
            star = {i, j} | {k for k in common if adj[k] & common}
            assert len(star) == n-1
            stars.add(frozenset(star))
    assert len(stars) == n
    profiles = set()
    for star in stars:
        counts = [sum((selected[j] >> i) & 1 for j in star) for i in range(length)]
        assert set(counts) == {8, n-8}
        profiles.add(sum((a == n-8) << i for i, a in enumerate(counts)))
    return profiles


def golay():
    # Keep one word per complementary pair. Scramble the message basis.
    rng = Random(2424)
    basis = [extend(1 << i) for i in range(12)]
    basis = [w for w in basis if not w & 1] + [
        w ^ basis[0] for w in basis[1:] if w & 1]
    assert len(basis) == 11 and binary_rank(basis) == 11
    for _ in range(200):
        a, b = rng.sample(range(11), 2)
        basis[a] ^= basis[b]
    words = span(basis)
    r = ranks(basis)
    assert Counter(r) == {0: 1, 6: 759, 10: 1288}
    labels = [i for i, q in enumerate(r) if q == 6]
    rng.shuffle(labels)
    records = dual_signatures(labels, 11)
    rng.shuffle(records)
    result = recover(records)
    # Only here use the original coordinates to check blind reconstruction.
    full = (1 << 24) - 1
    octads = [words[i] if weight(words[i]) == 8 else full ^ words[i]
              for i in labels]
    actual = {sum(((a >> j) & 1) << i for i, a in enumerate(octads))
              for j in range(24)}
    assert result == actual
    assert binary_rank(octads) == 12
    assert Counter(map(weight, records)) == {0: 1, 352: 276, 384: 1771}
    print("24:", len(labels), "labels of rank 6. Recovered all", len(result),
          "coordinate profiles from shuffled binary signatures.")


def rm32():
    # Nonconstant monomials on F_2^5, with the constant word factored out.
    forms = [sum(1 << x for x in range(32) if (x >> i) & 1) for i in range(5)]
    basis = forms + [a & b for a, b in combinations(forms, 2)]
    words = span(basis)
    assert len(set(words)) == 32768
    r = ranks(basis)
    distribution = Counter((min(weight(w), 32-weight(w)), q)
                           for w, q in zip(words, r))
    assert distribution == {(0, 0): 1, (8, 6): 620, (12, 10): 13888,
                            (16, 6): 31, (16, 10): 4340, (16, 14): 13888}
    low = {i for i, q in enumerate(r) if q == 6}
    labels = sorted(low)
    signatures = dual_signatures(labels, 15)
    assert Counter(map(weight, signatures)) == {
        0: 1, 256: 651, 320: 18228, 336: 13888}
    pairs = {sum((((w >> i) ^ (w >> j)) & 1) << k for k, w in enumerate(basis))
             for i, j in combinations(range(32), 2)}
    assert len(pairs) == 496 and all(weight(signatures[i]) == 256 for i in pairs)
    print("32: all 496 actual pairs are among 651 minimum nonzero signatures.")
    star = recover_special_star(low)
    octads = list(low-star)
    rng = Random(3232)
    rng.shuffle(octads)
    trimmed = dual_signatures(octads, 15)
    assert Counter(map(weight, trimmed)) == {0: 1, 240: 496, 256: 155,
                                             304: 17360, 320: 14756}
    rng.shuffle(trimmed)
    result = recover(trimmed)
    true_words = [words[i] if weight(words[i]) == 8 else words[i] ^ ((1 << 32)-1)
                  for i in octads]
    actual = {sum(((a >> j) & 1) << i for i, a in enumerate(true_words))
              for j in range(32)}
    assert result == actual
    assert binary_rank(true_words) == 16
    print("32: after removing the 31 linear classes, recovered", len(result),
          "coordinate profiles.")


def recover_special_star(low):
    """Use only the set of low labels and binary addition in message space."""
    adj = {v: {w for w in low if v ^ w in low} for v in low}
    assert {len(row) for row in adj.values()} == {90}
    stars = set()
    for x, y in combinations(low, 2):
        if y not in adj[x]:
            continue
        common = adj[x] & adj[y]
        assert len(common) == 33
        star = frozenset({x, y} | {z for z in common if len(adj[z] & common) >= 28})
        assert len(star) == 31
        stars.add(star)
    assert len(stars) == 63
    assert all(len(s & t) == 1 for s, t in combinations(stars, 2))
    for s in stars:
        assert binary_rank(s) == 5
    selected = []
    for star in stars:
        if all((adj[x] & adj[y] & adj[x ^ y]) - star
               for x, y in combinations(star, 2)):
            selected.append(star)
    assert len(selected) == 1
    # The original ordering starts with the five linear monomials.
    assert selected[0] == frozenset(range(1, 32))
    print("32: rank-six sum graph has 63 stars. Addition singles out the linear one.")
    return selected[0]


if __name__ == "__main__":
    golay()
    rm32()
