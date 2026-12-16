# SPDX-License-Identifier: Apache-2.0
"""Finite checks for RankEight.md. Run beside tensor_stars.py, Python 3.10+, NumPy."""
from collections import Counter

import calculated_sign as c
import fromflag as f
from tensor_stars import bins, derivative

if not __debug__:
    raise RuntimeError("Enable assertions")


def even_capacities(base):
    """Upper bound each even word by the smallest of its eight ambient counts."""
    cap = Counter()
    for u in range(256):
        if u.bit_count() % 2 or any(derivative(u, k) for k in range(3)):
            continue
        n = min(bins[base ^ h][c.row(u, j)] for j, h in enumerate(c.offset))
        if n:
            cap[u] = n
    return cap


def short_index(block, reading):
    assert bins[block][reading] == 1
    i, = [i for i, (chi, d) in enumerate(c.entries)
          if d == block and c.reading(chi) == reading]
    return i


def in_second_frame(i):
    # H = D-2. Invert two applications of U to read H as D.
    for _ in range(11):
        i = int(f.perm[i])
    chi, block = c.entries[i]
    assert block in c.regular
    return block, c.reading(chi)


eight = Counter([15, 51, 85, 105, 153, 165, 195, 255])


def second_word(block, reading):
    """Find the word filling this regular reading, assuming rank eight."""
    base = block & ~c.infinity_mask
    ds = [base ^ h for h in c.offset]
    j = ds.index(block)
    assert block in c.regular
    assert even_capacities(base) == eight
    left = [bins[d].copy() for d in ds]
    for u in eight:
        for k in range(8):
            left[k][c.row(u, k)] -= 1
            assert left[k][c.row(u, k)] >= 0
    if reading == 4:
        assert bins[block][reading] == 1 and c.row(51, j) == reading
        return 51
    assert reading == 0 and bins[block][reading] == left[j][reading] == 2
    odd = [u for u in range(256) if u.bit_count() % 2
           and all(left[k][c.row(u, k)] > 0 for k in range(8))]
    if block == 733:
        assert ds[4] in c.regular and left[4][7] == 2
        assert [u for u in odd if c.row(u, 4) == 7] == [112]
        assert c.row(112, j) == reading
        return 112
    assert [u for u in odd if c.row(u, j) == reading] == [22]
    return 22


def second_sign(block, reading):
    u = second_word(block, reading)
    j = c.offset.index(block & c.infinity_mask)
    # The shared point has local label 3, the middle cube bit.
    negative = sum(u >> k & 1 for k in range(8) if not (j ^ k) & 2) % 2
    return 1 - 2 * negative


def check():
    assert f.D & {(v - 2) % 13 for v in f.D} == {1}
    cap = even_capacities(178)
    assert cap == eight + Counter({0: 2})
    print("Even capacities on cube 178", sorted(cap.items()))
    for u, step, target in [(15, 4, (735, 1997)), (51, 2, (1999, 733)),
                            (105, 4, (2012, 975))]:
        labels = [short_index(178 ^ c.offset[j], c.row(u, j))
                  for j in (1, 1 ^ step)]
        pair = [in_second_frame(i) for i in labels]
        assert pair == [(target[0], 4), (target[1], 0)]
        signs = [second_sign(*p) for p in pair]
        assert signs == [1, -1]
        del cap[u]
        print("Excluded", u, "short indices", labels, "second readings", pair, "signs", signs)
    assert sum(cap.values()) == 7
    print("Remaining capacity", sum(cap.values()), "required", 8)


if __name__ == "__main__":
    check()
