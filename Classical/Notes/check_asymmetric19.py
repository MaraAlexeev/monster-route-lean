"""Rebuild and verify the asymmetric three-trace control with no dependencies."""
from collections import Counter
from hashlib import sha256
from random import Random

SIZE = 4189


def construct():
    rng = Random(713)
    stubs = list(range(SIZE)) * 6
    rng.shuffle(stubs)
    edges = []
    nb = [set() for _ in range(SIZE)]

    def ball(v):
        ans = {v}
        for _ in range(3):
            ans.update(set().union(*(nb[j] for j in ans)))
        return ans

    def add(x, y, z):
        edges.append((x, y, z))
        nb[x].update((y, z))
        nb[y].update((x, z))
        nb[z].update((x, y))

    def remove_far(forbidden):
        for _ in range(100000):
            j = rng.randrange(len(edges))
            if forbidden.isdisjoint(edges[j]):
                break
        else:
            raise RuntimeError("No far edge found")
        a, b, c = edges[j]
        edges[j] = edges[-1]
        edges.pop()
        nb[a].difference_update((b, c))
        nb[b].difference_update((a, c))
        nb[c].difference_update((a, b))
        return a, b, c

    skipped = []
    for i in range(0, len(stubs), 3):
        x, y, z = stubs[i:i+3]
        if {y, z}.isdisjoint(ball(x)) and z not in ball(y):
            add(x, y, z)
        else:
            skipped.append((x, y, z))
    print("Postponed triples", len(skipped))
    for x, y, z in skipped:
        avoid = ball(x) | ball(y) | ball(z)
        a, b, c = remove_far(avoid)
        add(x, b, c)
        avoid.update(ball(a))
        d, e, f = remove_far(avoid)
        add(y, e, f)
        avoid.update(ball(d))
        g, h, i = remove_far(avoid)
        add(z, h, i)
        add(a, d, g)
    return edges


def check(edges):
    """Use only the completed edge list. Check every vertex and every row."""
    n = SIZE
    assert n * 47 == 196883 and len(edges) == 2 * n
    adj = [set() for _ in range(n)]
    pivots, independent, free = {}, [], []
    for j, edge in enumerate(edges):
        assert len(set(edge)) == 3 and all(0 <= a < n for a in edge)
        for a in edge:
            others = set(edge) - {a}
            assert adj[a].isdisjoint(others)
            adj[a].update(others)
        # Find a basis of incidence rows over F_2. Use the remaining
        # coordinates to separate the signed copies modulo vertex flips.
        row = sum(1 << a for a in edge)
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
            independent.append(j)
        else:
            free.append(j)
    assert len(independent) == n and len(free) >= 46
    assert all(len(row) == 12 for row in adj)
    reached = {0}
    queue = [0]
    for i in queue:
        for j in adj[i] - reached:
            reached.add(j)
            queue.append(j)
    assert len(reached) == n
    print("Connected vertices", len(reached))
    print("Edges, binary rank, free signs", len(edges), len(independent), len(free))

    # Row i of A^2 counts common neighbors. Every adjacent pair already
    # has a neighbor on its own triple. The upper bound rules out extras.
    histograms = []
    for i, row in enumerate(adj):
        square = Counter(k for j in row for k in adj[j])
        assert square.pop(i) == 12
        assert len(square) == 132 and all(a == 1 for a in square.values())
        assert all(square[j] == 1 for j in row)
        # A^3 - A = (A^2 - 12I)A + 11A.
        diff = Counter(k for j in square for k in adj[j])
        for j in row:
            diff[j] += 11
        assert diff[i] == 12
        assert all(j == i or v % 19 != 12 for j, v in diff.items())
        histogram = Counter(diff.values())
        histogram[0] = n - len(diff)
        histograms.append(tuple(sorted(histogram.items())))
    colors = {h: j for j, h in enumerate(sorted(set(histograms)))}
    c = [colors[h] for h in histograms]
    refined = {(c[i], tuple(sorted(c[j] for j in row))) for i, row in enumerate(adj)}
    print("Initial and refined colors", len(colors), len(refined))
    assert len(refined) == n
    p = 19
    assert 12 * 25 % p == 13858 * pow(3, -1, p) % p == 15
    assert 25 % p == 899 % p == 6
    assert 965 * pow(9, -1, p) % p != 0
    assert 12 * 36 % p == 14 and 2050 * pow(9, -1, p) % p == 4
    print("All graph and coefficient checks passed.")
    return free[:46]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    graph = construct()
    print("Edge list SHA-256", sha256(str(graph).encode()).hexdigest())
    marked = {i: k for k, i in enumerate(check(graph), 1)}
    import sys
    if len(sys.argv) == 2:
        import subprocess
        data = "".join("%d %d %d %d\n" % (*edge, marked.get(i, 0))
                       for i, edge in enumerate(graph))
        sys.stdout.flush()
        subprocess.run([sys.argv[1]], input=data, text=True, check=True)
