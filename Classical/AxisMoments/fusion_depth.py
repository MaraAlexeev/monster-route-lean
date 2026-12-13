# SPDX-License-Identifier: Apache-2.0
"""Tensor depth and fusion by the degree-196883 Monster character.

Run python3 -B /path/to/fusion_depth.py in a directory containing
CTblLib 1.3.11 data/ctomonst.tbl. Python 3.9+ and its standard library
suffice. The table is parsed as data, never executed. Row numbers are
one-based, in CTblLib order.
https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html

The final bound counts ordinary diagrams built from a symmetric cubic
and the metric with labelled external slots. It tests spanning all
invariants at once, not sparse constructions of selected maps.
"""

import hashlib
import re
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, prod
from pathlib import Path


D = 196883
SHA256 = "e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f"


def fields(text):
    """Split the first bracketed list, respecting nested lists."""
    assert text.startswith("[")
    depth, start = 1, 1
    for pos, ch in enumerate(text[1:], 1):
        if depth == 1 and ch in ",]":
            yield text[start:pos]
            start = pos + 1
            if ch == "]":
                return
        depth += (ch == "[") - (ch == "]")
    raise ValueError("Unterminated list")


@lru_cache(None)
def value(s):
    """Store integers directly and cyclotomic sums as (coefficient, turns)."""
    if s.lstrip("-").isdigit():
        return int(s)
    terms = []
    for term in s.replace("-", "+-").split("+"):
        if not term:
            continue
        if term.lstrip("-").isdigit():
            terms.append((int(term), Fraction(0)))
            continue
        match = re.fullmatch(r"(-?)(?:(\d+)\*)?E\((\d+)\)(?:\^(\d+))?", term)
        if not match:
            raise ValueError("Unknown cyclotomic term " + term)
        sign, coefficient, order, exponent = match.groups()
        c = (-1 if sign else 1) * int(coefficient or 1)
        terms.append((c, Fraction(int(exponent or 1), int(order)) % 1))
    assert terms
    return tuple(terms)


def galois(x, power):
    if isinstance(x, int):
        return x
    assert all(gcd(power, angle.denominator) == 1 for _, angle in x)
    return tuple((c, (power * angle) % 1) for c, angle in x)


def read_table():
    data = Path("ctomonst.tbl").read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Expected CTblLib 1.3.11 data/ctomonst.tbl")
    text = "".join(data.decode("latin1").split())
    # The first argument after M is a list of information strings.
    body = text.split('MOT("M",', 1)[1].split("],", 1)[1].split(");", 1)[0]
    centralizers, _, irreducibles, *_ = fields("[" + body + "]")
    centralizers = list(map(int, fields(centralizers)))
    order = centralizers[0]
    assert all(order % z == 0 for z in centralizers)
    sizes = [order // z for z in centralizers]
    assert sum(sizes) == order and len(sizes) == 194
    rows = []
    for s in fields(irreducibles):
        match = re.fullmatch(r"\[GALOIS,\[(\d+),(\d+)\]\]", s)
        if match:
            index, power = map(int, match.groups())
            assert 1 <= index <= len(rows)
            row = [galois(x, power) for x in rows[index - 1]]
        else:
            row = list(map(value, fields(s)))
        assert len(row) == len(sizes) and isinstance(row[0], int)
        rows.append(row)
    assert len(rows) == len(sizes) and rows[0] == [1] * len(sizes)
    assert sum(row[0] ** 2 for row in rows) == order
    primary, = (row for row in rows if row[0] == D)
    assert all(isinstance(x, int) for x in primary)
    return sizes, rows, primary


@lru_cache(None)
def root_mean(n):
    """A primitive nth root has Galois average mu(n)/phi(n)."""
    mu, phi, rest = 1, n, n
    for prime in range(2, n + 1):
        if rest % prime == 0:
            phi -= phi // prime
            mu = 0 if rest % (prime * prime) == 0 else -mu
            while rest % prime == 0:
                rest //= prime
        if rest == 1:
            break
    return Fraction(mu, phi)


@lru_cache(None)
def product_mean(x, y):
    """Mean of conjugate(x)*y. Averaging the factors separately is invalid."""
    a = ((x, Fraction(0)),) if isinstance(x, int) else x
    b = ((y, Fraction(0)),) if isinstance(y, int) else y
    return sum(c * d * root_mean((v - u).denominator)
               for c, u in a for d, v in b)


def integral(numerator, order):
    result = Fraction(numerator, order)
    assert result.denominator == 1 and result >= 0, result
    return result.numerator


def fusion_matrix(rows, sizes, primary):
    """Check orthogonality and compute m_ij = <chi_i, P chi_j> exactly.

    The scalar products are rational integers, so averaging each complete
    summand over Galois conjugation leaves their totals unchanged.
    """
    n, order = len(rows), sum(sizes)
    matrix = [[0] * n for _ in range(n)]
    for i, left in enumerate(rows):
        for j in range(i + 1):
            inner = fused = 0
            for x, y, size, p in zip(left, rows[j], sizes, primary):
                if x == 0 or y == 0:
                    continue
                term = (x * y if isinstance(x, int) and isinstance(y, int)
                        else product_mean(x, y)) * size
                inner += term
                fused += term * p
            assert inner == order * (i == j), (i + 1, j + 1)
            # P is real, so the matrix is symmetric.
            matrix[i][j] = matrix[j][i] = integral(fused, order)
    degrees = [row[0] for row in rows]
    for i, row in enumerate(matrix):
        assert sum(m * d for m, d in zip(row, degrees)) == D * degrees[i]
    return matrix


def tensor_depth(rows, sizes, primary, matrix):
    order = sum(sizes)
    # Direct character averages are independent checks on matrix powers.
    means = [[x if isinstance(x, int) else product_mean(x, 1)
              for x in row] for row in rows]
    mult = [1] + [0] * (len(rows) - 1)
    depth = [None] * len(rows)
    powers = []
    for k in range(9):
        weights = [s * p ** k for s, p in zip(sizes, primary)]
        direct = [integral(sum(w * v for w, v in zip(weights, row)), order)
                  for row in means]
        assert direct == mult
        assert sum(a * row[0] for a, row in zip(mult, rows)) == D ** k
        assert sum(a * a for a in mult) == invariant_dim(sizes, primary, 2 * k)
        for i, a in enumerate(mult):
            if a and depth[i] is None:
                depth[i] = k
        powers.append(mult)
        mult = [sum(a * b for a, b in zip(row, mult)) for row in matrix]
    assert None not in depth
    assert [depth.count(k) for k in range(9)] == [1, 1, 4, 8, 19, 40, 85, 32, 4]
    assert [sum(a > 0 for a in v) for v in powers] == [1, 1, 6, 14, 33, 73, 158, 190, 194]
    return depth, powers


def invariant_dim(sizes, primary, k):
    return integral(sum(s * p ** k for s, p in zip(sizes, primary)), sum(sizes))


def diagram_bound(k, budget):
    """An upper bound for the dimension spanned at k labelled ends.

    Remove closed components, which only contribute scalar factors. With
    v labelled cubic vertices and labelled ports there are (3v+k-1)!!
    pairings. Each automorphism fixing the labelled ends has at most two
    choices per vertex, by exploring each component from an end. Hence
    each orbit of vertex and port relabellings has at least v! 3^v elements.
    """
    bound = sum(Fraction(prod(range(1, 3 * v + k, 2)), factorial(v) * 3 ** v)
                for v in range(k % 2, budget + 1, 2))
    return bound.numerator // bound.denominator


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the exact checks")
    sizes, rows, primary = read_table()
    matrix = fusion_matrix(rows, sizes, primary)
    depth, powers = tensor_depth(rows, sizes, primary, matrix)
    print("CTblLib 1.3.11 M, SHA-256", SHA256)
    print("depth   new   in power   first-occurrence row numbers")
    for k, multiplicities in enumerate(powers):
        indices = [str(i + 1) for i, r in enumerate(depth) if r == k]
        count = sum(a > 0 for a in multiplicities)
        print(f"{k:5} {len(indices):5} {count:10}   " + " ".join(indices))
    print("\nFusion multiplicities grouped by depth (ordered pairs)")
    grouped = [[0] * 9 for _ in range(9)]
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            grouped[depth[i]][depth[j]] += a
    for row in grouped:
        print(" ".join(f"{a:8}" for a in row))
    assert all(not a or abs(i - j) <= 1
               for i, row in enumerate(grouped) for j, a in enumerate(row))
    assert sum(map(sum, grouped)) == 8388690
    print("Total oriented multiplicity", sum(map(sum, grouped)))
    slots = max(depth[i] + depth[j] + 1 for i, row in enumerate(matrix)
                for j, a in enumerate(row) if a)
    assert slots == 16
    print("Maximum slots for one transition", slots)
    leaves = [i for i, r in enumerate(depth) if r == 8]
    assert [i + 1 for i in leaves] == [16, 17, 26, 27]
    print("\nrow   degree   multiplicity in power 8   sole neighbour   neighbour degree")
    for i in leaves:
        assert sum(matrix[i]) == 1
        j = matrix[i].index(1)
        assert depth[j] == 7 and rows[j][0] == D * rows[i][0]
        print(i + 1, rows[i][0], powers[8][i], j + 1, rows[j][0])
    print("\nslots   diagram upper bound through 18 vertices   invariant dimension")
    for k in (15, 16):
        bound = diagram_bound(k, 18)
        dim = invariant_dim(sizes, primary, k)
        assert bound < dim
        print(k, bound, dim)
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
