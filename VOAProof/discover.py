"""Reproduce the 26 images checked independently in Certificate.lean.

This search is optional. Lean needs no Python code or external data.
All source vectors are in Euclidean coordinates multiplied by 60.
"""
from collections import Counter, defaultdict
from pathlib import Path

RHO = [0, 1, 2, 3, 4, 5, 6, 23]
ROOTS = [
    [1, -1, -1, -1, -1, -1, -1, 1],
    [2, 2, 0, 0, 0, 0, 0, 0],
] + [[2 * ((j == i + 1) - (j == i)) for j in range(8)] for i in range(6)]


def dot(a, b):
    assert len(a) == len(b)
    return sum(x * y for x, y in zip(a, b))


def blocks(k):
    """One shifted E8 block of squared norm at most four."""
    def visit(y, t, norm, parity):
        i = len(y)
        if i == 8:
            if sum(t) % 4 == 0:
                yield y, norm, dot(RHO, t)
            return
        for a in range(-44 + parity, 10, 2):
            b = 30 * a + 2 * k * RHO[i]
            if norm + b * b <= 14400:
                yield from visit(y + [b], t + [a], norm + b * b, parity)

    for parity in range(2):
        yield from visit([], [], 0, parity)


def find_frame():
    # For norm-four w with (v,w) = 4, v - 2w has norm eight like v.
    v = [60 * t for t in [1, -1, 1, 1, 1, 1, -1, 1]] + [0] * 16
    frame = [v]
    for k in range(30):
        candidates = list(blocks(k))
        index = defaultdict(list)
        for y, norm, pairing in candidates:
            index[norm, pairing % 60].append(y)
        for a, n, t in candidates:
            if dot(a, v[:8]) != 14400:
                continue
            for b, m, u in candidates:
                for c in index[14400 - n - m, (-62 * k - t - u) % 60]:
                    w = [x - 2 * y for x, y in zip(v, a + b + c)]
                    if [-x for x in w] not in frame:
                        frame.append(w)
    assert len(frame) == 24
    assert all(dot(a, b) == 28800 * (a == b) for a in frame for b in frame)
    return frame


def generators():
    roots = [
        [30 * x if j == i else 0 for j in range(3) for x in root]
        for i in range(3) for root in ROOTS
    ]
    first = roots[0]
    return [[x - y for x, y in zip(e, first)] for e in roots] + [
        [30 * x for x in first],
        [2 * x - 31 * y for x, y in zip(RHO * 3, first)],
    ]


def mask(row):
    return sum((x % 2) << i for i, x in enumerate(row))


def code(rows):
    words = {0}
    for row in rows:
        n = mask(row)
        if n not in words:
            words |= {w ^ n for w in words}
    assert len(words) == 4096
    return words


def golay():
    def entry(i, j):
        if 11 in (i, j):
            return int(i != j)
        return int((j - i) % 11 in (0, 1, 3, 4, 5, 9))

    return code([
        [int(i == j) for j in range(12)] + [entry(i, j) for j in range(12)]
        for i in range(12)
    ])


def octads(words):
    return [(0, w) for w in words if bin(w).count("1") == 8]


def extend(perm, src, dst):
    # A partial bijection preserves the histogram of octad intersections.
    # Fixing five positions reduces equivalent branches of the search.
    i = len(perm)
    if i == 24:
        return perm

    def refine(items, pos):
        return [(2 * signature + ((w >> pos) & 1), w) for signature, w in items]

    a = refine(src, i)
    counts = Counter(s for s, _ in a)
    for j in range(24):
        if j in perm or (i < 5 and i != j):
            continue
        b = refine(dst, j)
        if counts == Counter(s for s, _ in b):
            answer = extend(perm + [j], a, b)
            if answer:
                return answer
    return None


def main():
    frame, gens = find_frame(), generators()
    assert all(dot(a, b) % 3600 == 0 for a in gens for b in frame)
    odd = next(a for a in gens if (dot(a, frame[0]) // 3600) % 2)
    frame = [
        b if (dot(odd, b) // 3600) % 4 == 1 else [-x for x in b]
        for b in frame
    ]
    rows = [[dot(a, b) // 3600 for b in frame] for a in gens]
    assert all(dot(a, b) * 450 == dot(c, d)
               for a, c in zip(rows, gens) for b, d in zip(rows, gens))
    src = code([[(x - r[0] % 2) // 2 for x in r] for r in rows])
    dst = golay()
    perm = extend([], octads(src), octads(dst))
    assert perm is not None
    rows = [[r[perm.index(i)] for i in range(24)] for r in rows]
    for r in rows:
        parity = r[0] % 2
        assert all(x % 2 == parity for x in r)
        assert sum(r) % 8 == 4 * parity
        assert mask([(x - parity) // 2 for x in r]) in dst
    source = Path(__file__).with_name("Certificate.lean").read_text()
    literal = "![" + ",\n    ".join("![" + ",".join(map(str, r)) + "]" for r in rows) + "]"
    assert literal in source
    print("Reproduced all 26 rows in Certificate.lean.")


if __name__ == "__main__":
    main()
