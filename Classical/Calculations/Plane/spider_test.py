# SPDX-License-Identifier: Apache-2.0
"""Local matrix and incidence checks for SpiderTest.md, using only Python.

The half-turn comparison in the note is a hypothesis. This script does not
assume any finite group model and does not verify that hypothesis.
"""

from itertools import combinations, permutations, product


def check_pencil():
    # Each row records the signed index of the image of one basis vector.
    unit = (1, 2, 3, 4, 5)
    moves = dict(c=(2, 1, 3, 4, 5), b=(1, 3, 2, 4, 5),
                 x=(1, 2, 4, 3, 5), d=(1, 2, 3, 5, 4),
                 e=(1, 2, 3, -5, -4))

    def act(word):
        image = unit
        for ch in word:
            image = tuple((1 if i > 0 else -1) * moves[ch][abs(i)-1]
                          for i in image)
        return image

    z = 'xbde' * 3
    w = 'dxedxd'
    t = 'cbxdexbc'
    assert act(z) == (1, -2, -3, -4, -5)
    assert act(w) == act('exdexe') == (1, 2, -3, -4, 5)
    assert act(t) == (-1, 2, 3, 4, -5)
    assert act(z + t) == act((z + 'c') * 2 + w)
    assert act((z + t)*2) == unit
    for i, j in zip('cbxde', 'cbxed'):
        assert act(z + t + i + z + t) == moves[j]
    print('D5 pencil reversals verified.')


def check_affine():
    # Basis a, b1, b2, b3, c1, c2, c3. Act on the right.
    nodes = range(7)
    neighbours = ((1, 2, 3), (0, 4), (0, 5), (0, 6), (1,), (2,), (3,))
    cartan = tuple(tuple(2 if i == j else -int(j in neighbours[i])
                         for j in nodes) for i in nodes)
    unit = tuple(tuple(int(i == j) for j in nodes) for i in nodes)
    delta = (3, 2, 2, 2, 1, 1, 1)

    def act(v, word):
        v = list(v)
        for i in word:
            v[i] = sum(v[j] for j in neighbours[i]) - v[i]
        return tuple(v)

    def matrix(word):
        return tuple(act(u, word) for u in unit)

    def shear(f):
        return tuple(tuple(u[j] + 3*f[i]*delta[j] for j in nodes)
                     for i, u in enumerate(unit))

    def turn(i, j, k):
        return (i+3, i, 0, j, k, 0, i, i+3)

    t1, t2, t3 = (turn(*ijk) for ijk in ((1, 2, 3), (2, 3, 1), (3, 1, 2)))
    a = t1 + t2
    b = t3 + t2
    word = (t1 + t2 + t3) * 2
    spider = (0, 1, 4, 0, 2, 5, 0, 3, 6)
    alpha = (-1, -1, 0, 1, 1, 1, 1)
    beta = (0, 0, 0, 0, -1, 0, 1)
    assert all(act(delta, (i,)) == delta for i in nodes)
    assert matrix(a * 3) == unit
    assert matrix(a + b + a[::-1] + b[::-1]) == matrix(word)
    assert matrix(word) == shear(beta)
    assert matrix(spider * 10) == shear(alpha)
    coeff = (-5, -4, -3, -2, -2, -1, 0)
    for j in nodes:
        assert alpha[j] + beta[j] == sum(coeff[i]*cartan[i][j] for i in nodes)
    for f in (alpha, beta):
        assert sum(f[i]*delta[i] for i in nodes) == 0
        reached = {i for i in nodes if abs(f[i]) == 1}
        for _ in nodes:
            reached |= {j for i in reached for j in neighbours[i]}
        assert reached == set(nodes)
    print('Affine E6 order, commutator, shears and Cartan identity verified.')


def check_directions():
    # The line at infinity is 9 in the cyclic labelling, centre point is 0.
    labels = set(range(13))
    lines = {j: {i for i in labels if (i+j) % 13 in {0, 1, 3, 9}}
             for j in labels}
    m, a = 9, 0
    infinity = lines[m]
    affine = labels - infinity

    def join(p, q):
        j, = [k for k in labels if p in lines[k] and q in lines[k]]
        return j

    def direction(p, q):
        y, = lines[join(p, q)] & infinity
        return y

    def half(axis, c, p):
        if p in lines[axis] or p == c:
            return p
        q, = lines[join(c, p)] - lines[axis] - {p, c}
        return q

    assert tuple(join(a, i) for i in (1, 12, 6)) == (0, 1, 3)
    assert direction(1, 6) == 5
    for c in affine:
        pencil = {j for j in labels if c in lines[j]}
        # A half-turn swaps the two complementary lines at each x.
        for x in infinity:
            u, v = [j for j in labels - {m, join(x, c)} if x in lines[j]]
            assert {half(m, c, p) for p in lines[u]} == lines[v]
        # Any two x choices admit a common comparison with a dual choice.
        for x, y in combinations(infinity, 2):
            assert any(not ({x, y} & lines[j]) for j in pencil)
    checked = 0
    for c, d, e in permutations(sorted(affine), 3):
        if len({join(a, p) for p in (c, d, e)}) < 3 or e in lines[join(c, d)]:
            continue
        checked += 1
        assert {direction(c, d), direction(d, e), direction(e, c)} == infinity - {a}
        for y in infinity - {a}:
            assert len({join(y, p) for p in (c, d, e)}) == 2
        for p in labels:
            q = p
            for t in (c, d, e)*2:
                q = half(m, t, q)
            assert p == q
        x = direction(c, e)
        axis = join(a, d)
        assert x not in lines[axis]
        assert tuple(half(axis, x, p) for p in (a, c, d, e)) == (a, e, d, c)
    assert checked == 108
    print(f'All {checked} ordered noncollinear examples at the chosen pencil verified.')


def check_cancellation():
    # Move each w to the right across the subsequent prescribed swaps.
    # Its label determines it, since w reverses the complementary A3.
    # Cancel adjacent equal involutions only, without using any other
    # identity among the three possible w's.
    for labels in product(range(3), repeat=3):
        if len(set(labels)) != 2:
            continue
        pending = []
        for fixed in labels * 2:
            pending = [(2*fixed-i) % 3 for i in pending]
            if pending and pending[-1] == fixed:
                pending.pop()
            else:
                pending.append(fixed)
        assert not pending
    print('All repeated-direction correction words cancel.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    check_pencil()
    check_affine()
    check_directions()
    check_cancellation()
