# SPDX-License-Identifier: Apache-2.0
"""Optional external control for SpiderTest.md. Requires mmgroup 1.0.8.

This checks exact products in the existing Bimonster implementation.
Neither the model nor this control is used by the conditional proof.
"""
from mmgroup.bimm import P3_BiMM

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

N = range(26)
near = [{j for j in N if (i < 13) != (j < 13)
         and (i+j) % 13 in (0, 1, 3, 9)} for i in N]


def recipe(m, c, x):
    word = []
    for y in sorted(near[m]):
        b, = near[c] & near[y]
        d, e = sorted(near[y] - {m, b})
        if y == x:
            word += [y, b, d, e]*3 + [c, b, y, d, e, y, b, c]
        else:
            word += [d, y, e, d, y, d]
    return P3_BiMM(word)


count = 0
for m in range(13, 26):
    for c in sorted(set(range(13))-near[m]):
        turns = [recipe(m, c, x) for x in sorted(near[m])]
        turns += [recipe(c, m, n) for n in sorted(near[c])]
        assert all(t == turns[0] for t in turns[1:]), (m, c)
        count += 1
    print("Passed through line", m-13, flush=True)
assert count == 117
print("All eight recipes agree for each of 117 nonincident pairs.")
