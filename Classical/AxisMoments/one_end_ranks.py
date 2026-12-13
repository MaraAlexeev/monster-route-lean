# SPDX-License-Identifier: Apache-2.0
"""Ordered port ranks through six, for ../Notes/OneEnd.md.
Use the same ctomonst.tbl as molien.py in the working directory."""
import independent_hexagon as ih
from fifth_from_ranks import pair
from molien import mean, p
from ordered_six import six_basis, prime
from math import isqrt


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert all(prime % i for i in range(2, isqrt(prime)+1))
    dims = [mean([a**j for a in p]) for j in range(7)]
    print("Ordered dimensions", dims)
    assert dims == [1, 0, 1, 1, 6, 26, 196]
    # Three pairings, three trees with two vertices and four leaves.
    four = []
    for i in (2, 3, 4):
        a, b = [-j for j in (2, 3, 4) if j != i]
        four.extend([[(-1, -i), (a, b)],
                     [(-1, 0), (-i, 0), (0, 1), (1, a), (1, b)]])
    # Use only the forest shapes from the trace rule, not their coefficients.
    five = list(ih.rules[5])+[ih.cycle(list(range(5)))+[(i,-1-i) for i in range(5)]]
    rule = ih.rules.pop(5)
    try:
        for diagrams in (four, five):
            G = [[pair([(g,1)],[(h,1)]) % prime for h in diagrams] for g in diagrams]
            r = 1
            for i,x in enumerate(G):
                assert x[i]
                r = r*x[i] % prime
                inv = pow(x[i],-1,prime)
                x[:] = [s*inv % prime for s in x]
                for y in G[i+1:]:
                    y[:] = [(v-y[i]*w) % prime for v,w in zip(y,x)]
            print("Size",len(G),"determinant",r,"modulo",prime,flush=True)
            assert r
        assert len(five)==26 and r==382709
    finally:
        ih.rules[5] = rule
    graphs, inverse = six_basis()
    assert len(graphs)==len(inverse)==196
    print("Ordered six independent tensors",len(graphs))


if __name__ == "__main__":
    main()
