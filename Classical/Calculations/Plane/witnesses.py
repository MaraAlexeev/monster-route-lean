# SPDX-License-Identifier: Apache-2.0
"""Check the one-vector witnesses. Only fromflag.py and NumPy are needed."""

from argparse import ArgumentParser
from math import lcm
import numpy as np
from fromflag import act_u, act_x, lattice, period, spin, startstate

# Target periods for regression only. The matrices do not depend on this list.
SAMPLES = [
    (0, 0, 13), (0, 1, 119), (0, 2, 66), (0, 5, 95),
    (0, 8, 94), (0, 10, 41), (2, 3, 29), (2, 4, 92),
    (4, 12, 59), (6, 11, 71), (12, 10, 62)
]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="also print all 169 periods at a = 1")
    args = parser.parse_args()
    U = act_u(lattice().astype(np.float32), spin())
    X = act_x()
    v = startstate()
    for label, word, target in [
        ("X", [X], 3), ("U", [U], 13), ("UX", [U, X], 70),
        ("UX U^2 X U^3 X^-1", [U, X, U, U, X, U, U, U, X, X], 59)
    ]:
        n = period(v, word, 119)
        print(label, n, flush=True)
        assert n == target

    cache = {}

    def entry(i, j):
        if (i, j) not in cache:
            w = [U, X] + [U] * i + [X] + [U] * j + [X]
            n = period(v, w, 119)
            if n is None:
                raise ValueError(f"No return by step 119 for ({i}, {j})")
            cache[i, j] = n
        return cache[i, j]

    for i, j, target in SAMPLES:
        n = entry(i, j)
        print(i, j, n, flush=True)
        assert n == target
    if args.all:
        for i in range(13):
            print(" ".join(f"{entry(i,j):3d}" for j in range(13)), flush=True)
    multiple = lcm(*cache.values())
    primes = [p for p in range(2, max(cache.values()) + 1)
              if multiple % p == 0 and all(p % k for k in range(2, p))]
    print("Primes", *primes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
