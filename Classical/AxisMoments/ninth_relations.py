# SPDX-License-Identifier: Apache-2.0
"""Eight exact ninth-degree relations from polarized seventh-degree diagrams.

Use the reference positive real algebra. For the notation and the GAP table
required by next_moments, see README.md. No ninth-degree closure is computed.
"""
from itertools import combinations

from next_moments import (Q, adjacency, calibrate, canon, diagrams, factorial,
                          matchings, parse, symmetries)


# Numbering for the ninth-degree Gram calculation, starting at zero.
WORDS = (
    "Txxx Txxx Txxx",
    "Exx Exx Exx Txxx",
    "T(xx)(xx)(xx) Txxx",
    "T((xx)(xx))((xx)(xx))x",
    "E(xx)(xx) Exx Txxx",
    "Rxxxxxx Txxx",
    "E(xx)(xx) T(xx)(xx)x",
    "Exx Exx T(xx)(xx)x",
    "E((xx)x)((xx)x) Txxx",
    "T((xx)x)((xx)x)((xx)x)",
    "Exx T((xx)x)(xx)(xx)",
    "T((xx)(xx))((xx)x)(xx)",
    "Exx Rxxxxxxx",
    "Exx T((xx)x)((xx)x)x",
    "T(((xx)x)x)((xx)(xx))x",
    "Exx R(xx)xxxxx",
    "T(((xx)x)x)(((xx)x)x)x",
    "T(((xx)x)x)((xx)x)(xx)",
    "R(xx)x(xx)x(xx)x",
    "Rxxxxxxxxx",
    "R((xx)(xx))xxxxx",
    "R(xx)(xx)(xx)xxx",
    "R((xx)x)xx(xx)xx",
    "R(xx)(xx)x(xx)xx",
    "R(xx)(xx)xxxxx",
    "R(xx)x(xx)xxxx",
    "R(xx)xx(xx)xxx",
    "R(((xx)x)x)xxxxx",
    "R((xx)x)(xx)xxxx",
    "R((xx)x)x(xx)xxx",
    "R((xx)x)xxxxxx",
    "R(xx)xxxxxxx",
)
OMIT = (15, 21, 23, 25, 26, 28, 29, 30)
KEEP = tuple(i for i in range(len(WORDS)) if i not in OMIT)


def rref(rows):
    """Exact reduced rows keyed by pivot column."""
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [Q(x, v[i]) for x in v]
                break
            v = [x - v[i]*y for x, y in zip(v, pivots[i])]
    for i in sorted(pivots, reverse=True):
        for j, v in pivots.items():
            if j < i and v[i]:
                pivots[j] = [x - v[i]*y for x, y in zip(v, pivots[i])]
    return pivots


def graph_key(word):
    # After substitution the old center need no longer be a centroid.
    # Recover the word by unlabelled graph isomorphism, keeping leaves.
    edges, n, _ = parse(word)

    def vertex(v):
        return v if v >= 0 else n-v-1

    return canon(adjacency([(vertex(i), vertex(j)) for i, j in edges]))[0]


def colored_gram(a):
    """Choose a red leaves of each diagram, up to automorphisms.

    Sum over all red subsets on the right for every matching. The image
    gives the left subset. This is constant on each double coset. For any
    fixed left and right subsets there are a! (7-a)! matching permutations.
    Thus up to this common factor the matrix is the Gram matrix for the
    separately symmetrized colored diagrams, each scaled by its orbit size
    and with the cubic scaled by sqrt(3).
    """
    masks = list(combinations(range(7), a))
    cuts, reps = [], {}
    words = list(diagrams(7))
    for w in words:
        rep = {}
        for mask in masks:
            if mask in rep:
                continue
            orbit = {tuple(sorted(h[i] for i in mask)) for h in symmetries(w)}
            for subset in orbit:
                assert subset not in rep
                rep[subset] = len(cuts)
            cuts.append((w, mask, len(orbit)))
        reps[w] = rep
    G = [[0]*len(cuts) for _ in cuts]
    for j, w in enumerate(words):
        for z in words[j:]:
            mass = 0
            for p, count, value in matchings(w, z):
                mass += count
                for subset in masks:
                    image = tuple(sorted(p[i] for i in subset))
                    r, s = reps[w][image], reps[z][subset]
                    G[r][s] += count*value
                    if z != w:
                        G[s][r] += count*value
            assert mass == factorial(7)
    assert G == list(map(list, zip(*G)))
    return cuts, G


def lift(w, mask):
    """Multiply by (x,x), or replace one or two red inputs by products."""
    if not mask:
        return "Exx " + w
    branch = "((xx)x)" if len(mask) == 1 else "(xx)"
    slots = iter(range(7))
    return "".join(branch if ch == "x" and next(slots) in mask else ch for ch in w)


def relations():
    """Return the coefficients in D_i = sum_j result[i][j] D_j."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    calibrate(14)
    order = OMIT + KEEP
    assert len(order) == 32 and set(WORDS) == set(diagrams(9))
    column = {graph_key(WORDS[i]): j for j, i in enumerate(order)}
    assert len(column) == len(order)
    rows = []
    for a, target in enumerate(((7, 6), (18, 15), (40, 31))):
        cuts, G = colored_gram(a)
        pivots = rref(G)
        assert (len(cuts), len(pivots)) == target
        # All seven-leaf vertex counts are odd. Drop the common sqrt(3)
        # and make the substitutions with the original, unscaled product.
        images = []
        for w, mask, size in cuts:
            n = parse(w)[1]
            assert n % 2 == 1
            images.append((column[graph_key(lift(w, mask))], size*3**(n//2)))
        for j in range(len(cuts)):
            if j in pivots:
                continue
            v = [0]*len(cuts)
            v[j] = 1
            for i, row in pivots.items():
                v[i] = -row[j]
            assert all(sum(x*y for x, y in zip(row, v)) == 0 for row in G)
            # In the positive real reference algebra this is a tensor
            # identity. Substitution in its diagonal polynomial preserves it.
            r = [0]*len(order)
            for x, (c, scale) in zip(v, images):
                r[c] += x*scale
            rows.append(r)
    reduced = rref(rows)
    assert set(reduced) == set(range(len(OMIT)))
    result = {}
    for p, i in enumerate(OMIT):
        r = reduced[p]
        assert all(r[j] == int(j == p) for j in range(len(OMIT)))
        coeffs = {j: -x for j, x in zip(KEEP, r[len(OMIT):]) if x}
        assert all(j < i for j in coeffs)
        assert parse(WORDS[i])[2] == sum(x*parse(WORDS[j])[2] for j, x in coeffs.items())
        result[i] = coeffs
    return result


if __name__ == "__main__":
    for i, coeffs in relations().items():
        print(i, WORDS[i], "=", " + ".join(f"({x}) D{j}" for j, x in coeffs.items()))
    print("Retained indices", *KEEP)
