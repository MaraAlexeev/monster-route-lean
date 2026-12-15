# SPDX-License-Identifier: Apache-2.0
"""Checks for Cube.md, OnePair.md and CloseTriples.md. No external packages.

Construct lines from path orbits. Compute with conjugate reflections in
each model, independently of the transfer-coordinate proof.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from five_switches import check_model

if not __debug__:
    raise SystemExit("Use Python without -O.")


def flood(start, moves):
    seen = {start}
    queue = deque(seen)
    while queue:
        for item in moves(queue.popleft()):
            if item not in seen:
                seen.add(item)
                queue.append(item)
    return seen


def test(p, small, expected):
    (_, _, misses, _), data = check_model(p, small)
    inside, outer, whole, line, step, roots, form = data
    I, N = set(inside), set(outer)
    z = line(roots[6])
    assert I.isdisjoint(N)

    # For distinct mirrors with norm-two normals the criterion here
    # for product order three is inner product +/-1.
    def braids(v, w):
        return v != w and form(v, w) in (1, p-1)

    missing = {line(step(v, 6)) for v in N if braids(v, z)} - (I | N)
    assert missing <= set(whole)
    assert misses == sum(not any(braids(v, line(r)) for r in roots[:5]) for v in N)

    # The path b,c,d,e,x carries z to six positions. Transport that line.
    move = {(v,i): line(step(v,i)) for v in N for i in range(6)}
    first = frozenset(flood(z, lambda v: (move[v,i] for i in range(1,6))))
    lines = flood(first, lambda L: (frozenset(move[v,i] for v in L) for i in range(6)))
    through = defaultdict(set)
    for L in lines:
        assert len(L) == 6
        for v in L:
            through[v].add(L)
    assert len(lines) == len(N) and all(len(through[v]) == 6 for v in N)

    def neighbors(v):
        return set().union(*through[v]) - {v}

    near = neighbors(z)
    far = N - near - {z}
    sight = Counter(sum(bool(neighbors(v) & L) for L in through[z]) for v in far)
    common = Counter(len(neighbors(v) & near) for v in far)
    off = Counter(len(L & near) for L in lines if z not in L)
    maxima = max(sight), max(common)
    print('  positions, triangle switches, all seven:', len(N), len(I), len(whole))
    print('  new thirds through z:', len(missing))
    print('  lines reached, common neighbors, off-line contacts:', sight, common, off)
    assert (len(missing), *maxima) == expected
    assert (not missing) == (misses == 1) == (max(sight) >= 5) == (max(common) >= 7)
    # The five path switches relabel the closing switch x. Enumerate the
    # commuting triples of distinct images, without assuming a matching.
    leaves = flood(line(roots[5]), lambda v: (line(step(v,i)) for i in range(5)))
    assert all(braids(v,z) for v in leaves)
    shortcuts = Counter()
    for triple in combinations(sorted(leaves), 3):
        if any(form(u,v) for u,v in combinations(triple, 2)):
            continue
        cube = [z]
        for r in triple:
            opposite = [line(tuple((a-form(u,r)*b) % p for a,b in zip(u,r))) for u in cube]
            assert all(v in neighbors(u) for u,v in zip(cube,opposite))
            cube.extend(opposite)
        assert len(set(cube)) == 8
        q = cube[-1]
        assert braids(z,q) and q in far
        shortcuts[len(near & neighbors(q))] += 1
    print('  common neighbors of opposite corners, number of cubes:', shortcuts)
    assert shortcuts == {(12 if small else 0): (15 if p == 2 else 120)}
    assert all(neighbors(v) & near for v in N if braids(v,z)) == small

    # The canonical choice uses x, x^(g^2), x^(g^4) for g=abcde.
    r = line(roots[5])
    q = z
    chosen = []
    for _ in range(3):
        chosen.append(r)
        q = line(tuple((a-form(q,r)*b) % p for a,b in zip(q,r)))
        for i in list(range(5))*2:
            r = line(step(r,i))
    assert r == chosen[0] and len(set(chosen)) == 3
    assert all(not form(r,s) for r,s in combinations(chosen,2))
    assert q in far and braids(z,q)
    assert len(near & neighbors(q)) == (12 if small else 0)

    # Cross-check the two-step route using the actual positions.
    # The path permutations conjugate x to oriented swaps. Track the
    # ordered pair 16 under these permutations, then test the endpoints.
    relabel = {(1,6):line(roots[5])}
    queue = deque(relabel)
    while queue:
        i,j = queue.popleft()
        for k in range(5):
            def swap(h):
                return k+2 if h == k+1 else (k+1 if h == k+2 else h)
            pair = swap(i),swap(j)
            image = line(step(relabel[i,j],k))
            if pair not in relabel:
                relabel[pair] = image
                queue.append(pair)
            assert relabel[pair] == image
    assert len(relabel) == 30
    assert chosen == [relabel[i,j] for i,j in [(1,6),(5,4),(3,2)]]
    # A transfer delta_ij first applies the oriented lift of (ji)
    # and then undoes its swap by a path word.
    def transfer(u,i,j):
        r = relabel[j,i]
        u = line(tuple((a-form(u,r)*b) % p for a,b in zip(u,r)))
        a,b = sorted((i-1, j-1))
        for k in list(range(a,b)) + list(range(b-2,a-1,-1)):
            u = line(step(u,k))
        return u
    first_step = transfer(z,2,6)
    second_step = transfer(first_step,4,6)
    assert first_step in near and second_step in neighbors(first_step)
    assert (second_step == q) == small
    # In transfer coordinates the shortcut differs by the fourth power.
    def delta(i, j):
        return tuple(int(k == i) - int(k == j) for k in range(1,7))

    def add(*rows):
        return tuple(map(sum,zip(*rows)))

    corner = add(delta(1,6),delta(5,4),delta(3,2))
    assert add(corner,delta(6,2),delta(6,4)) == (1,-2,1,-2,1,1)

    # In the unquotiented ternary model the bare graph also contains
    # an induced cube with a two-step diagonal. Verify all 28 pairs.
    if p == 3 and not small:
        def position(word):
            u = [0]*6
            for i in word:
                if i == 5:
                    u[0],u[5] = u[5]+1,u[0]-1
                else:
                    u[i],u[i+1] = u[i+1],u[i]
            return tuple(a % 3 for a in u)
        by_position = {position(word): v for v,word in outer.items()}
        assert len(by_position) == 243
        rows = [(0,0,0,0),(0,0,1,-1),(1,-1,0,0),(1,-1,1,-1),
                (0,1,-1,0),(0,1,1,1),(-1,-1,-1,0),(-1,-1,1,1)]
        vertices = [by_position[tuple(a % 3 for a in row)+(0,0)] for row in rows]
        assert len(set(vertices)) == 8
        for i,j in combinations(range(8),2):
            assert (vertices[i] in neighbors(vertices[j])) == ((i ^ j) in (1,2,4))
        middle = by_position[tuple(a % 3 for a in delta(3,1))]
        assert middle in near & neighbors(vertices[7])
        print('  induced cube without commuting moves: shortcut verified')

    if small:
        # Check the VLS incidence condition at every point and line.
        assert I | N == set(whole)
        assert set(whole) == {line(v) for v in product(range(3), repeat=6)
                              if sum(x*x for x in v) % 3 == 2}
        assert I == {v for v in whole if sum(v) % 3 == 0}
        for v in N:
            adj = neighbors(v)
            assert len(adj) == 30
            assert Counter(len(L & adj) for L in lines if v not in L) == {2:75}
            for w in N - {v}:
                assert len(adj & neighbors(w)) == (9 if w in adj else 12)
        assert Counter(sum(1 for v in N if braids(v,r)) for r in I) == {54:45}


if __name__ == '__main__':
    for p, small, expected in [(2,False,(1,4,6)),(3,False,(60,3,6)),
                               (5,False,(1220,2,4)),(3,True,(0,6,12))]:
        print('mod',p,'six coordinates' if small else 'full plane')
        test(p,small,expected)
