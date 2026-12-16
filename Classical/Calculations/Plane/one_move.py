# SPDX-License-Identifier: Apache-2.0
"""Three small reading checks. Python 3.10+, NumPy."""
import calculated_sign as c
import fromflag as f
from tensor_stars import bins, derivative

if not __debug__:
    raise RuntimeError("Enable assertions")

affine = [u for u in range(256) if u.bit_count() % 2 == 0
          and all(derivative(u, i) == 0 for i in range(3))]
assert len(affine) == 16


def test(block, reading, expected):
    assert block in c.regular and bins[block][reading] > 0
    base = block & ~c.infinity_mask
    j = c.offset.index(block ^ base)
    counts = [bins[base ^ h] for h in c.offset]
    bounds = {}
    for u in range(256):
        if c.row(u, j) != reading or not (u.bit_count() % 2 or u in affine):
            continue
        if any(not a[c.row(u, k)] for k, a in enumerate(counts)):
            continue

        # Reserve one copy of u. Bound each remaining even multiplicity
        # by its smallest remaining reading count at the eight vertices.
        def capacity(v):
            return min(a[c.row(v, k)] - int(c.row(v, k) == c.row(u, k))
                       for k, a in enumerate(counts))

        bounds[u] = int(u in affine) + sum(capacity(v) for v in affine)
    print("Block", block, "reading", reading, "even-count bounds", bounds)
    assert [u for u in bounds if bounds[u] >= 8] == [expected]


def endpoint(j):
    # A copy of word 15 on cube 178, taken back to the D-2 frame.
    block, reading = 178 ^ c.offset[j], c.row(15, j)
    label, = [i for i, (chi, d) in enumerate(c.entries)
              if d == block and c.reading(chi) == reading]
    i = label
    for _ in range(11):
        i = int(f.perm[i])
    chi, d = c.entries[i]
    return label, d, c.reading(chi)


def middle_face(word, block):
    # Point 1 on D-2 is point 3 on D, so use the middle cube bit.
    j = c.offset.index(block & c.infinity_mask)
    parity = sum(word >> k & 1 for k in range(8) if not ((j ^ k) & 2)) % 2
    return 1 - 2 * parity


if __name__ == "__main__":
    assert f.D & {(v - 2) % 13 for v in f.D} == {1}
    test(434, 8, 15)
    assert endpoint(1) == (53442, 735, 4)
    assert endpoint(5) == (59568, 1997, 0)
    test(735, 4, 51)
    test(1997, 0, 22)
    assert middle_face(51, 735) == 1 and middle_face(22, 1997) == -1
    print("One move, opposite signs. Rank eight excluded.")
