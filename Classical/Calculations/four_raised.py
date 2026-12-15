# SPDX-License-Identifier: Apache-2.0
"""Necessary integer tests for two raised elliptic labels, FourRaised.md §6.

Only depends on the Python standard library. A group is a pair (size, excess).
The search allows *any* internal matching when size + excess >= 11 and
overestimates the room for external mates. Surviving data need not occur.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def weight(group):
    size, excess = group
    return size + 1 - excess


@lru_cache(None)
def order(A, B, mates=0):
    a, e = A
    b, f = B
    floor = 2+e+f if a+b >= 9 else 0
    if not mates:
        return floor
    return max(floor, 10*mates-2*a*b, 9-2*min(a,b)-e-f, 10-a-b-e-f)


def groups(left=36, lower=(1,0), singles=0, needed=9):
    """All sorted profiles with <=2 singletons and >=9 zero-excess groups."""
    if left == 0:
        if needed <= 0:
            yield ()
        return
    for a in range(lower[0], min(8,left)+1):
        if left//a < needed:
            break
        if a == 1 and singles >= 2:
            continue
        for e in range(lower[1] if a == lower[0] else 0, a):
            for rest in groups(left-a, (a,e), singles+(a==1), needed-(e==0)):
                yield ((a,e),) + rest


def distribute(A, pending, budget, tail, result=()):
    """Assign A's remaining labels to later groups or pair them internally."""
    if pending == 0:
        yield result + tail
        return
    if not tail:
        if sum(A) >= 11 and pending % 2 == 0:
            yield result
        return
    B, available, room = tail[0]
    for m in range(min(available, pending)+1):
        extra = order(A,B,m) - order(A,B)
        if extra > min(budget, room):
            continue
        new = result
        if available > m:
            new += ((B, available-m, room-extra),)
        yield from distribute(A, pending-m, budget-extra, tail[1:], new)


@lru_cache(None)
def feasible(nodes):
    if not nodes:
        return True
    return any(feasible(tuple(sorted(rest)))
               for rest in distribute(*nodes[0], nodes[1:]))


def admits_mates(P):
    nodes = []
    for i,A in enumerate(P):
        room = 2*weight(A)-1 - sum(order(A,B) for j,B in enumerate(P) if i!=j)
        if room < 0:
            return False
        nodes.append((A,A[0],room))
    return feasible(tuple(nodes))


def main():
    counts, survivors = Counter(), set()
    total = 0
    for P in groups():
        total += 1
        if not admits_mates(P):
            continue
        zero = tuple(a for a,e in P if not e)
        counts[len(zero)] += 1
        for r in range(2,len(zero)+1):
            for Q in set(combinations(zero,r)):
                if sum(Q) < 22:
                    continue
                if Q[-1] < 5 or Q[-2] < 4:
                    continue
                # Remove a largest tree to minimize the remaining three largest.
                if r >= 4 and sum(Q[-4:-1]) >= 9:
                    continue
                survivors.add(Q)
    print("Initial profiles",total)
    print("Passing the mate and degree bounds",sorted(counts.items()))
    print("Possible large assignments",sorted(survivors))
    assert counts == {9:201, 10:70, 11:18, 12:3}
    assert not survivors


if __name__ == "__main__":
    main()
