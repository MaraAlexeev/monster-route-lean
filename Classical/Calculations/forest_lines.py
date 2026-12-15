# SPDX-License-Identifier: Apache-2.0
"""Quartic pencil upper bounds, in units of 1/4, for FourRaised.md §7."""
from math import comb


def shapes(left, length, minimum=0):
    """Nondecreasing d_i-2, of sum left."""
    if length == 0:
        if left == 0:
            yield ()
        return
    for r in range(minimum, min(7, left//length)+1):
        for other in shapes(left-r, length-1, r):
            yield (r+2,) + other


def upper(t, groups):
    # Baseline Hodge term 36 and 34-t fixed marks of weight two.
    dp = {0:4*(104-2*t)}
    for d in groups:
        floor = max(2,16-2*d)
        after = {}
        for used, old in dp.items():
            for k in range(d//2+1):
                # Each moving pair costs 5+(4-floor)/2 instead of 4.
                value = old + k*(12-2*floor)
                value += (4-floor)*comb(k,2) + used*k
                j = used + k
                after[j] = min(after.get(j,value), value)
        dp = after
    return min(cost for j,cost in dp.items() if 34-t-2*j <= 13)


if __name__ == "__main__":
    worst = [max(upper(t,S) for S in shapes(t,17-t)) for t in range(2,14)]
    print("Four times worst degrees",worst)
    assert all(val < 324 for val in worst)
    print("Fourteen mergers", list(shapes(14,3)))
    assert all(sum(S[-2:])>=11 for S in shapes(14,3))
    margin = []
    for groups in shapes(14,3):
        movers = (2,1,1) if groups[0] >= 4 else (1,1,2)
        value = 4*76 - 2*5  # five pairs of lines in different pieces
        for d,k in zip(groups,movers):
            assert 2*k <= d
            floor = max(2,16-2*d)
            value += (12-2*floor)*k+(4-floor)*comb(k,2)
        margin.append(value)
    print("Four times chosen degrees at fourteen",margin)
    assert max(margin)==318
