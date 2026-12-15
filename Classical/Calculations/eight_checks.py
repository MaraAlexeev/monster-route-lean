# SPDX-License-Identifier: Apache-2.0
"""Exact contractions for EightAxes, independent of a model for the small algebra.

Run with sympy. Uses the full trace formulas in EightTraceReview. The primaries
a and b are orthonormal in A, y is unit in H. Each needed expression contains
at most three copies of a or at most two copies each of a and b, or two y's.
All unspecified products are formal. This verifies arithmetic, not existence.
"""
from itertools import combinations
import sympy as S

R = S.Rational
cubic = S.Symbol("cubic")
p, q = S.symbols("aa_bb ab_ab")  # full product pairings
d = "d"                          # e-omega/3
# Expand the letters in a word in stress coordinates. End pairs
# become linear combinations of stress vectors, singletons and products.
def pair(a, b):
    if a == b == d:
        return {"E": R(8, 9), "F": R(2, 9)}   # d^2, since d=(2E-F)/3
    if d in (a, b):
        t = b if a == d else a
        return {t: R(-1, 6) if t == "y" else R(4, 3)}
    return {"".join(sorted([a, b])): 1}


def inner(l, r):
    if l == r and l in ("E", "F", "a", "b", "y", d):
        return {"E": 4, "F": 8, d: R(8, 3)}.get(l, 1)
    if len(l) > len(r):
        l, r = r, l
    if len(r) == 1:
        if l == d or r == d:
            t = r if l == d else l
            return {"E": R(8, 3), "F": R(-8, 3)}.get(t, 0)
        return 0
    if len(l) == 2:
        if l == r == "ab":
            return q
        assert {l, r} == {"aa", "bb"}
        return p
    if l in ("E", "F", d):
        if r == "ab":
            return 0
        return ({"E": R(1, 2), "F": R(3, 2), d: R(-1, 6)} if r == "yy"
                else {"E": 2, "F": 0, d: R(4, 3)})[l]
    assert l == "a" and r == "aa", (l, r)
    return cubic


def triple(l, m, r):
    # m is a single letter, l and r are components of end pairs.
    if m == d:
        if l == "yy":
            l, r = r, l
        return (R(-2, 3) if l == "F" else R(-1, 6) if l == "y"
                else R(4, 3)) * inner(l, r)
    if l in ("E", "F") or r in ("E", "F"):
        if r in ("E", "F"):
            l, r = r, l
        return (inner(m, r) * (R(1, 2) if l == "E" else R(3, 2))
                if m == "y" else (2 if l == "E" else 0) * inner(m, r))
    if len(l) == 2:
        l, r = r, l
    assert len(l) == 1
    return inner("".join(sorted([l, m])), r)


def tree(a, b, m, c, t):
    return sum(i*j*triple(l, m, r) for l, i in pair(a, b).items()
               for r, j in pair(c, t).items())


def paired(a, b, c, t):
    return sum(i*j*inner(l, r) for l, i in pair(a, b).items()
               for r, j in pair(c, t).items())


def T(w):
    if len(w) == 1:
        return 0
    if len(w) == 2:
        return 4620*inner(*w)
    if len(w) == 3:
        a, b, c = w
        return 900*sum(i*inner(l, c) for l, i in pair(a, b).items())
    if len(w) == 4:
        a, b, c, t = w
        return (166*(paired(a, b, c, t) + paired(a, t, b, c))
                - 116*paired(a, c, b, t)
                + 52*(inner(a, b)*inner(c, t) + inner(a, c)*inner(b, t)
                      + inner(a, t)*inner(b, c)))
    assert len(w) == 5 and len(set(w)) < 5
    total = 0
    for i in range(5):
        a, b, c, t, r = w[i:] + w[:i]
        total += 30*tree(a, b, c, t, r) + 4*tree(a, t, c, b, r) - 22*tree(a, r, c, b, t)
    for i, j in combinations(range(5), 2):
        if not inner(w[i], w[j]):
            continue
        total += (R(8, 900)*inner(w[i], w[j])
                  * T("".join(w[k] for k in range(5) if k not in (i, j))))
    return total


def shifted(w, i):
    return sum(S.binomial(i, k)*R(2, 3)**(i-k)*T(d*k+w) for k in range(i+1))


for w, expected in [("a", (0, 0, 0)), ("aa", (768, 3808, 44)),
                    ("aaa", (64*cubic, 816*cubic, 20*cubic))]:
    x, y, z = (shifted(w, i) for i in range(3))
    top = (2*z - 3*y + x)/3
    half = 2*(x - y + top)
    assert (half, x-half-top, top) == expected
r, s, t = (shifted("yy", i) for i in (1, 2, 3))
assert (r, s, t) == (2930, R(4245, 2), R(6887, 4))
assert (t - R(3, 2)*s + r/2)/3 == 1
for i, k in enumerate((282, 292)):
    assert S.expand(shifted("aabb", i) - shifted("abab", i) - k*(p-q)) == 0
print("Block, projection and ordered commutator traces passed.")

tetrahedron = 156 + 3*155*44 + 20*155*42
delta_A = 156**2 + 155*44**2 - tetrahedron
gap = 156**2 - 156 - 155*44
assert delta_A == 10*gap == 173600
assert R(1, 64) + R(3, 4)*R(15, 16) + R(64*155*42, 126976) == 4
assert 126976 == 256*496
for i in (1, 2):
    assert 256*(1 + 240*R(1, 8)**i) == (7936 if i == 1 else 1216)
assert 496 == 1 + 240 + 255
assert 240*119 == 255*112
assert R((240+8)*240, 496)-8 == 112
for total, nonsing, sing in [(196884, 496, 527), (4372, 16, -17), (276, -16, 15)]:
    assert total == 2452 + 256*nonsing + 128*sing
print("Cancellation, mean, peak counts and character arithmetic passed.")
