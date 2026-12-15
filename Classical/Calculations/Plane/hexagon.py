# SPDX-License-Identifier: Apache-2.0
"""Incidence and permutation checks for Hexagon.md."""

def adjacent(i, j):
    return (i < 13) != (j < 13) and (i+j) % 13 in (0, 1, 3, 9)


def ring(nodes):
    n = len(nodes)
    assert len(set(nodes)) == n
    for i, a in enumerate(nodes):
        assert {b for b in nodes if adjacent(a, b)} == {nodes[i-1], nodes[(i+1) % n]}


def propagate(start, steps):
    ends = {start, (start+1) % 12}
    for i in steps:
        edge = {i, (i+1) % 12}
        assert len(ends & edge) == 1
        ends ^= edge
    return ends


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    first = (15, 1, 13, 0, 14)
    second = (8, 18, 4, 23, 6, 20, 7)
    ring(first + (12,))
    ring(first + second)
    assert [v for v in second if adjacent(12, v)] == [23]
    assert propagate(0, range(1, 5)) == propagate(5, range(6, 12)) == {0, 5}
    assert propagate(8, (7, 6, 5, 9, 10, 11)) == {0, 5}
    print('Induced cycles, one attachment and all three end swaps verified.')

    def fourth_power(v):
        v = list(v)
        for i in (0, 5, 2, 1, 4, 3)*4:
            if i < 5:
                v[i], v[i+1] = v[i+1], v[i]
            else:
                v[0], v[5] = v[5]+1, v[0]-1
        return v

    delta = [1, -2, 1, -2, 1, 1]
    assert fourth_power([0]*6) == delta
    for j in range(6):
        assert fourth_power([int(i == j) for i in range(6)]) == [
            x + int(i == j) for i, x in enumerate(delta)]
    print('The fourth power has constant nonzero residue modulo three.')
