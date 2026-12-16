# SPDX-License-Identifier: Apache-2.0
"""Exhaust the local spectra for OppositeCube.md. Run next to tensor_stars.py."""
from functools import lru_cache

import calculated_sign as c
from tensor_stars import bins, derivative

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(base):
    cube = [base ^ a for a in c.offset]
    regular = [j for j, d in enumerate(cube) if d in c.regular]
    assert regular == ([1, 2, 5, 6, 7] if base == 122 else [2, 3, 4, 5, 7])
    strings = [u for u in range(256)
               if all(bins[d][c.row(u, j)] for j, d in enumerate(cube))]
    assert len(strings) == 54

    # Count exact multiplicities at regular vertices only.
    keys = [(j, m) for j in regular for m in sorted(bins[cube[j]])]
    start = tuple(bins[cube[j]][m] for j, m in keys)
    uses = {u: tuple(keys.index((j, c.row(u, j))) for j in regular) for u in strings}
    options = [[u for u in strings if i in uses[u]] for i in range(len(keys))]

    @lru_cache(None)
    def complete(left):
        """Every completion uses at least one string hitting the chosen bin."""
        if not any(left):
            return {()}
        live = {u for u in strings if all(left[k] for k in uses[u])}
        choices = min(([u for u in options[i] if u in live]
                       for i, n in enumerate(left) if n), key=len)
        ans = set()
        for u in choices:
            rest = list(left)
            for k in uses[u]:
                rest[k] -= 1
            ans.update(tuple(sorted(part + (u,))) for part in complete(tuple(rest)))
        return ans

    ranks = []
    assert len(complete(start)) == 4
    for words in sorted(complete(start)):
        assert len(words) == 24
        even = [u for u in words if u.bit_count() % 2 == 0]
        # At irregular vertices a multiplicity cannot exceed its ambient dimension.
        if any(sum(c.row(u, j) == m for u in words) > n
               for j, d in enumerate(cube) if j not in regular
               for m, n in bins[d].items()):
            continue
        ranks.append(len(even))
        if even:
            assert all(not derivative(u, k) for u in words for k in range(3))
        assert all(not derivative(u, k) for u in even for k in range(3))
        for i in range(4):
            opposite_pair = (1 << i) | (1 << (7-i))
            assert not any((u ^ opposite_pair) in words for u in words)
    print("Cube", base, "multisets", len(ranks), "even counts", sorted(ranks))
    assert sorted(ranks) == [0, 0, 8]


if __name__ == "__main__":
    check(122)
    check(248)
