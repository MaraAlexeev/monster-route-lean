#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exact arithmetic in Genus19Proof.md and MarkedPencil.md. Python 3.8+.

These are degree calculations. They cannot check coverage, gluing,
transversality, the existence of the test curves, or the application to VOAs.
Run without -O so that all assertions are executed.
"""
from fractions import Fraction as Q
from itertools import product


def six_marks(multiplicity, a, b):
    """One ordered moving pair per curve, two distinct fixed base points."""
    h2, hc, c2 = 16, 19, 9
    hd = 3 * h2 - hc
    cd = 3 * hc - c2
    mixed = 9 * h2 - 6 * hc + c2
    m = multiplicity
    d = cd - m
    canonical = hd + m
    square = mixed - m * m
    ramification = square + canonical + 2 * d
    if m == 2:
        assert (d, canonical, square, mixed, ramification) == (46, 31, 35, 39, 158)

    ordered = d * (d - 1)
    total = ordered**2
    sibling = Q(ramification * ordered, total)
    fixed = Q(m * (d - 1) * ordered, total)
    cross = Q(mixed * (d - 1)**2, total)
    hodge = 8 + 15 - 1
    delta = 80 + c2 + 4 * (15 - 1)
    bound = 12 * hodge - 2 * delta + a + b + 8 * (2 + Q(canonical, d))
    for weight in (a, b):
        bound += (4 - (12 - weight)) * sibling
        bound += 2 * (weight + 2 - (12 - 2)) * fixed
    return bound + 4 * (4 - 2) * cross


def moving_pair(d, weight):
    psi = 2 - Q(3, d)
    sibling = Q(2 * d - 2, d * (d - 1))
    return 2 * weight * psi + (2 * weight - (12 * weight - 12)) * sibling


def plane_test(h, d, centers, fixed, moving, M):
    """Upper bounds with M the order at the next nonseparating node."""
    square = d * d - 4 * centers
    delta = (3 + centers) + square + 4 * (h - 1)
    assert delta == {6: 47, 3: 27, 1: 12}[h]
    assert 2 * (19 - h) == fixed + 2 * moving
    unit = moving_pair(d, 2)
    base = 12 * h + fixed * M - delta * M
    if h == 6:
        assert moving_pair(d, 3) - unit == Q(-1, 3)
        cross_labels = 4 * moving * (moving - 1) // 2
        return base + moving * unit + Q(M * cross_labels, d * d)
    return base + max(moving * unit, 7 + (moving - 2) * unit)


def main():
    if not __debug__:
        raise RuntimeError("Rerun without -O to check the arithmetic.")
    for m, worst in enumerate((Q(1091, 4512), Q(3698, 50807), Q(-448, 4761))):
        bounds = {(a, b): six_marks(m, a, b) for a, b in product((2, 3), repeat=2)}
        assert max(bounds.values()) == bounds[3, 3] == worst
        assert (worst < 0) == (m == 2)
        print("Multiplicity", m, "worst degree", worst)
        if m == 2:
            for weights, value in bounds.items():
                assert value < 0
                print("  weights", weights, "degree", value)
    for row, threshold, worst, slope in (
        ((6, 6, 4, 14, 6), 3, -2, Q(-94, 3)),
        ((3, 4, 0, 4, 14), 3, -14, -23),
        ((1, 3, 0, 2, 17), 2, -21, -10),
    ):
        value = plane_test(*row, threshold)
        assert value == worst < 0
        assert plane_test(*row, threshold + 1) - value == slope < 0
        print("Plane test, genus", row[0], "M >=", threshold,
              "degree at threshold", value, "slope", slope)


if __name__ == "__main__":
    main()
