# SPDX-License-Identifier: Apache-2.0
"""Exact checks for Equality.md. Run python3 -B equality.py. No third-party code."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb


D = 196883
A = Q(13858, 3)


def partitions(n, least, largest):
    """Virasoro monomials ordered by decreasing positive parts."""
    if n == 0:
        yield ()
    for k in range(min(n, largest), least - 1, -1):
        for p in partitions(n - k, least, k):
            yield (k,) + p


@lru_cache(None)
def matrix_element(h, word):
    """<h|L_a L_b ... |h> by commuting inversions, with c/12 = 2."""
    if not word:
        return 1
    if word[0] < 0 or word[-1] > 0:
        return 0
    if word[0] == 0:
        return h * matrix_element(h, word[1:])
    if word[-1] == 0:
        return h * matrix_element(h, word[:-1])
    for j, (a, b) in enumerate(zip(word, word[1:])):
        if a <= b:
            continue

        def replace(pair):
            return matrix_element(h, word[:j] + pair + word[j + 2:])

        result = replace((b, a)) + (a - b) * replace((a + b,))
        if a + b == 0:
            result += 2 * (a**3 - a) * replace(())
        return result
    raise ArithmeticError("No inversion in a word with positive left and negative right ends")


def ward(n, parts):
    value = 1
    for k in parts:
        value *= n + k - 2
        n -= k
    return value


def projection(n, h):
    """Return b^T G^(-1) b and the ordered coefficients G^(-1) b."""
    basis = list(partitions(n - h, 2 if h == 0 else 1, n - h))
    rhs = [ward(n, p) for p in basis]
    rows = []
    for p, u in zip(basis, rhs):
        row = [matrix_element(h, p[::-1] + tuple(-k for k in q)) for q in basis]
        rows.append(list(map(Q, row + [u])))
    for i in range(len(rows)):
        pivot = rows[i][i]
        if pivot <= 0:
            raise ArithmeticError(f"Bad Gram pivot at n={n}, h={h}, i={i}")
        rows[i] = [x / pivot for x in rows[i]]
        for j in range(len(rows)):
            if i != j:
                factor = rows[j][i]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
    coeff = {p: row[-1] for p, row in zip(basis, rows)}
    return sum(u * coeff[p] for p, u in zip(basis, rhs)), coeff


def check_casimirs():
    # Coefficients needed to obtain C_2(I) and C_4(I) in the vacuum family.
    assert projection(4, 2)[0] == Q(49, 41)
    assert projection(6, 2)[0] == Q(10991, 6929)
    assert projection(6, 4)[0] == Q(83, 27)
    assert projection(5, 3)[0] == Q(283, 141)
    assert Q(5 * D, 213) - Q(7, 3) == A
    print("n  size  raw/d  vacuum/d^2  remainder/d")
    for n in range(4, 13):
        raw = Q(D, 3) + (n - 3) * (A + Q(1, 3)) + comb(n - 1, 3) + int(n == 4)
        vac, coeff = projection(n, 0)
        remainder = raw - D * vac
        print(n, len(coeff), raw, vac, remainder)
        if n == 6:
            assert D * coeff[(2, 2, 2)] == 124
        if n == 10:
            assert vac == Q(294148, 590649)
            # Compare with Matsuo's full kappa_10 minus L_-8 L_-2 1 / 12.
            expected = {
                (10,): 1182, (8, 2): Q(613, 2) - Q(1, 12), (7, 3): 207,
                (6, 4): 141, (6, 2, 2): 41, (5, 5): 74, (5, 3, 2): 64,
                (4, 4, 2): Q(99, 4), (4, 3, 3): 24, (4, 2, 2, 2): Q(9, 2),
                (3, 3, 2, 2): Q(13, 2), (2, 2, 2, 2, 2): Q(7, 60),
            }
            assert {p: D * a for p, a in coeff.items()} == expected
        if n == 12:
            assert vac == Q(282875933416397, 518707716131049)
            assert remainder == Q(20620704, 878199601)
        else:
            assert remainder == 0


def check_characters():
    # Normalize Eisenstein series to constant 1 and derive the MLDE constants
    # from q^-1 and q^0 of the vacuum character, with the next coefficient zero.
    a = (Q(32, 3) - 504 * Q(14, 9)) / (240 + 504)
    b = a + Q(14, 9)
    assert (a, b) == (-Q(290, 279), Q(16, 31))
    # The same constants from Tuite and Van's l=2 equation at c=24.
    c = 24
    assert a == -Q(5, 124) * (704 + 240 * c + 21 * c**2) / 720
    assert b == Q(35, 248) * c * (144 + 66 * c + 5 * c**2) / 30240
    # Ramanujan derivative of j-744, with Delta=(E4^3-E6^2)/1728.
    assert -Q(4, 3) - a + b == Q(2, 9)
    assert 744 * b == 1728 * Q(2, 9)
    # Compare polynomials of degree <= 3 at four points over the rationals.
    for i in range(4):
        x = Q(i)
        quad = x**2 - Q(3, 2) * x + Q(16, 31)
        first, second = 1, 0
        for k in (0, 2, 4):
            first, second = (x - Q(k, 12)) * first, (x + 1 - Q(k, 12)) * second + 2 * k * first
        assert first + a * x + b == (x + 1) * quad
        assert second + 240 * a * x - 504 * b == (x + 1) * (12 * x - Q(8064, 31))
        numerator = 62 * (x + 1) * (Q(8064, 31) - 12 * x)
        denominator = 62 * (x + 2) * ((x + 1)**2 - Q(3, 2) * (x + 1) + Q(16, 31))
        assert numerator - (14268 * x + 16512) == -744 * quad
        assert denominator - (403 * x - 126) == (62 * x + 248) * quad
    assert 14268 * (-126) - 16512 * 403 != 0
    assert Q(9, 4) - Q(64, 31) == Q(23, 124)
    print("MLDE, indicial polynomial, irrational-root exclusion and J checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks")
    check_casimirs()
    check_characters()
