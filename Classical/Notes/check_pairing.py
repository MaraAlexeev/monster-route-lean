# SPDX-License-Identifier: Apache-2.0
"""Check the two small algebras and the trace expansions in PairingControl.md.

This verifies finite examples of the block arithmetic. The random multiplication
tables have the four-part grading and a symmetric cubic. We do not require them
to satisfy the numerical trace laws of a vertex operator algebra.
"""

from itertools import combinations_with_replacement, permutations, product
from random import Random


def example(lam):
    # Use index 0 for the unit, followed by two vectors in each plane.
    entries = {(0, i, i): 1 for i in range(7)}
    entries.update({(1, 3, 5): 1, (1, 4, 6): -1,
                    (2, 3, 6): -lam, (2, 4, 5): -lam})
    return {t: v for triple, v in entries.items() for t in permutations(triple)}


def check_planes():
    first, second = example(1), example(2)
    assert all(first.get((1, i, j)) == second.get((1, i, j))
               for i, j in product(range(7), repeat=2))
    cycle = (0, 3, 4, 5, 6, 1, 2)
    planes = [(1, 2), (3, 4), (5, 6)]
    for lam, table in [(1, first), (2, second)]:
        invariant = all(table.get(tuple(cycle[i] for i in t)) == v
                        for t, v in table.items())
        assert invariant == (lam == 1)
        for start in range(3):
            a, b, c = planes[start:] + planes[:start]
            for x, y in product(range(-5, 6), repeat=2):
                mat = [sum(v * table.get((i, j, k), 0)
                           for i, v in zip(a, (x, y))) for j, k in product(b, c)]
                det = mat[0] * mat[3] - mat[1] * mat[2]
                norm = sum(v*v for v in mat)
                if start == 0:
                    assert det == -x*x - lam**2*y*y
                    assert norm == 2*(x*x + lam**2*y*y)
                else:
                    assert det == -lam*(x*x + y*y)
                    assert norm == (1 + lam**2)*(x*x + y*y)
    print("Chosen operator unchanged. Pairing determinants and length sums passed.")


def check_blocks():
    rng = Random(2943)
    checks = 0
    for dims in [(2, 1, 3, 2), (3, 2, 2, 2), (2, 3, 4, 3), (4, 3, 3, 3)]:
        indices = range(sum(dims))
        U, A, B, C = [range(sum(dims[:i]), sum(dims[:i+1])) for i in range(4)]
        grade = [j for j, d in enumerate(dims) for _ in range(d)]
        table = {}
        for i, j, k in combinations_with_replacement(indices, 3):
            # Labels add by bitwise XOR in the four-group.
            if grade[i] ^ grade[j] ^ grade[k] == 0:
                value = rng.randrange(-5, 6)
                for triple in permutations((i, j, k)):
                    table[triple] = value

        def g(i, j, k):
            return table.get((i, j, k), 0)

        for a in A:
            tr2 = sum(g(a, i, j)*g(a, j, i) for i, j in product(indices, repeat=2))
            common = sum(g(a, u, i)**2 for u, i in product(U, A))
            mixed = sum(g(a, b, c)**2 for b, c in product(B, C))
            assert tr2 == 2*(common + mixed)
        for a, b, c in product(A, B, C):
            tr3 = sum(g(a, i, j)*g(b, j, k)*g(c, k, i)
                      for i, j, k in product(indices, repeat=3))
            linear = sum(g(u, a, i)*g(u, b, j)*g(i, j, c)
                         for u, i, j in product(U, A, B))
            linear += sum(g(u, a, i)*g(u, c, k)*g(i, b, k)
                          for u, i, k in product(U, A, C))
            linear += sum(g(u, b, j)*g(u, c, k)*g(a, j, k)
                          for u, j, k in product(U, B, C))
            cubic = sum(g(i, j, c)*g(i, b, k)*g(a, j, k)
                        for i, j, k in product(A, B, C))
            assert tr3 == linear + cubic
            checks += 1
    print(f"Second traces passed. Checked {checks} mixed third trace expansions.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_planes()
    check_blocks()
