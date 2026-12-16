# SPDX-License-Identifier: Apache-2.0
"""Three local counts and one edge for OneEdge.md. Python 3.10+, NumPy."""
import calculated_sign as c
import tensor_stars as t
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")


def even(word):
    return word.bit_count() % 2 == 0


def affine(word):
    return even(word) and all(not t.derivative(word, i) for i in range(3))


def readings(base, word):
    return [(base ^ shift, c.row(word, j)) for j, shift in enumerate(c.offset)]


def capacity(base, word):
    return min(t.bins[d][r] for d, r in readings(base, word))


def even_places(base):
    return [w for w in range(256) if affine(w)
            for _ in range(capacity(base, w))]


def source():
    base = 178
    slots = even_places(base)
    assert slots == [0, 0, 15, 51, 85, 105, 153, 165, 195, 255]
    assert base ^ c.offset[4] == 434 and 434 in c.regular
    assert t.bins[434][8] == 1
    assert [w for w in slots if c.row(w, 4) == 8] == [15]
    rivals = [w for w in range(256) if not even(w)
              and c.row(w, 4) == 8 and capacity(base, w)]
    assert rivals == [1, 7, 11, 13, 131, 133, 137, 143]
    for w in rivals:
        # At each listed vertex the common reading has multiplicity one.
        lost = {}
        for j, (d, r) in enumerate(readings(base, w)):
            for a in slots:
                if c.row(a, j) == r and t.bins[d][r] == 1:
                    lost.setdefault(a, j)
        print("Rival", w, "excludes (even word, vertex)", sorted(lost.items()))
        assert 15 in lost and len(slots) - len(lost) < 8


def rotated_bin(base, vertex, reading, expected):
    slots = even_places(base)
    assert slots == [15, 51, 85, 105, 153, 165, 195, 255]
    remaining = [t.bins[base ^ shift].copy() for shift in c.offset]
    for w in slots:
        for j in range(8):
            r = c.row(w, j)
            assert remaining[j][r] > 0
            remaining[j][r] -= 1
    possible = [w for w in slots if c.row(w, vertex) == reading]
    possible += [w for w in range(256)
                 if not even(w) and c.row(w, vertex) == reading
                 and all(remaining[j][c.row(w, j)] > 0 for j in range(8))]
    assert possible == [expected]
    d = base ^ c.offset[vertex]
    assert d in c.regular
    print("Block", d, "reading", reading, "multiplicity", t.bins[d][reading],
          "can use only", expected)
    # Both vertices have their middle bit set, so the face is 2,3,6,7.
    assert vertex & 2
    return (expected & 0b11001100).bit_count() % 2


def edge():
    # The permutation is the right action of U. Ignore its signs on basis lines.
    inverse = {int(y): x for x, y in enumerate(f.perm)}
    assert len(inverse) == len(c.entries)
    labels = []
    for j in [1, 5]:
        d, r = readings(178, 15)[j]
        assert d in c.regular and t.bins[d][r] == 1
        a, = [a for a, (chi, block) in enumerate(c.entries)
              if block == d and c.reading(chi) == r]
        b = inverse[inverse[a]]
        chi2, d2 = c.entries[b]
        labels.append((d, r, a, b, d2, c.reading(chi2)))
    print("Before and after U^(-2)", labels)
    assert labels == [(179, 7, 53442, 66790, 735, 4),
                      (435, 8, 59568, 97069, 1997, 0)]
    assert {i for i in f.both if (179 >> (i-1)) & 1} == f.on(8) | {2}
    assert {2, 6, 9} <= f.on(7) and 435 == 179 ^ f.points({9})
    for index, block, position in [(53442, 179, 18), (59568, 435, 0),
                                   (66790, 735, 22), (97069, 1997, 13)]:
        assert f.short[index][1:] == ('single', block, position)
    assert rotated_bin(730, 3, 4, 51) == 0
    assert rotated_bin(1736, 7, 0, 22) == 1


if __name__ == "__main__":
    assert list(c.offset) == [0, 1, 4, 5, 256, 257, 260, 261]
    source()
    edge()
    print("The rank-eight case forces opposite signs on one edge.")
