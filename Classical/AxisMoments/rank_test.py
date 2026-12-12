# SPDX-License-Identifier: Apache-2.0
"""Two finite Boolean systems. See RankTest.md for the filtration and proof."""

from fractions import Fraction
from functools import lru_cache
from math import comb


def rank(rows):
    """Exact sparse row reduction over the rationals."""
    basis = {}
    for source in rows:
        row = {j: Fraction(v) for j, v in source.items() if v}
        while row:
            lead = min(row)
            if lead not in basis:
                coeff = row[lead]
                basis[lead] = {j: v / coeff for j, v in row.items()}
                break
            coeff = row[lead]
            for j, v in basis[lead].items():
                new = row.get(j, 0) - coeff * v
                if new:
                    row[j] = new
                else:
                    row.pop(j, None)
    return len(basis)


def size(mask):
    return bin(mask).count("1")


@lru_cache(None)
def multiples(m, a, D):
    # In the d=1 summand the empty mask stands for d. Each row is
    # d(s-a) times a squarefree monomial of degree at most D-2.
    rows = []
    for A in range(1 << m):
        if size(A) > D - 2:
            continue
        row = {A: size(A) - a}
        for i in range(m):
            bit = 1 << i
            if not A & bit:
                row[A | bit] = 1
        rows.append(row)
    return rows, rank(rows)


@lru_cache(None)
def filtered_rank(m, a, k, D):
    assert 1 <= k <= D
    rows, total = multiples(m, a, D)
    high = rank({j: v for j, v in row.items() if size(j) > k}
                for row in rows)
    # One extra dimension for the value at the origin.
    return 1 + sum(comb(m, i) for i in range(min(m, k) + 1)) - total + high


def run(m, a):
    # Independent enumeration of the solution set.
    count = 1 + sum(size(A) == a for A in range(1 << m))
    print(f"m={m}  a={a}  solutions={count}")
    print(" D   r(2,D)   r(3,D)   r(2,D+1)   certified")
    history = []
    for D in range(2, m + 3):
        u = filtered_rank(m, a, 2, D)
        history.append(u)
        if D == 2:
            print(f"{D:2} {u:8}        -          -")
            continue
        v = filtered_rank(m, a, 3, D)
        w = filtered_rank(m, a, 2, D + 1)
        certified = u == v == w
        if certified:
            assert u == count
        print(f"{D:2} {u:8} {v:8} {w:10}   {certified}")
    assert certified
    return history


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    half = run(8, Fraction(1, 2))
    two = run(8, 2)
    assert half == [37, 29, 29, 29, 29, 29, 9, 2, 1]
    assert two == [37] + [29] * 8
    print("Both systems agree through D=7 and differ at D=8.")
