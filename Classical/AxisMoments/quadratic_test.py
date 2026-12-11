# SPDX-License-Identifier: Apache-2.0
"""Exact checks for Quadratic.md. The local VOA results are inputs."""
from fractions import Fraction as Q

from pair_test import A, b, d, n, pairs, test as cubic


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # A sign is a quadratic in the multiplication slice and the axis.
    eigenvalues = [b, -Q(1, 24), Q(11, 24), Q(1, 48)]
    mult = [1, 96255, 4371, 96256]
    signs = [1, 1, 1, -1]
    assert sum(mult) == d
    assert sum(t * k for t, k in zip(eigenvalues, mult)) == 0
    assert sum(t**2 * k for t, k in zip(eigenvalues, mult)) == A * n

    def sign(t, projection):
        return (1 + Q(512, 7) * (t*t - Q(5, 12)*t - Q(11, 576))
                - Q(2560, 3)*projection)

    assert [sign(t, n if i == 0 else 0)
            for i, t in enumerate(eigenvalues)] == signs
    scalar = 1 + Q(512, 7)*(A*n/d - Q(11, 576)) - Q(2560, 3)*n/d
    assert scalar * d == sum(k*s for k, s in zip(mult, signs)) == 4371
    print("Mean sign scalar", scalar)

    # Cauchy on a+b+d'-h/2+omega/8 in units of 1/1024.
    H = Q(2048, 5)
    gram = [[3*256 + 6*13, 3*64, 3*256],
            [3*64, H, H],
            [3*256, H, 12288]]
    v = [1, -Q(1, 2), Q(1, 8)]
    norm = sum(x*y*entry for x, row in zip(v, gram)
               for y, entry in zip(v, row))
    inner = sum(x*y for x, y in zip(v, [3*32, 0, 256]))
    assert norm == Q(5446, 5) and inner == 128
    assert inner**2 / norm > 15
    limit = (256-13)//(15-13)
    assert limit == 121
    print("Common neighbor bound", limit)

    # Crossing and internal path counts. The size of the small orbit is m.
    mu = Q(16, 3)
    gap = (32-5)/(mu-5)
    minimum = (256-4)/(mu-4)
    assert (gap, minimum) == (81, 189)
    # Upper bound on paths divided by m is slope*m - intercept.
    slope = 1 + (limit-1)*(mu-4)/9
    intercept = 1 + (limit-1)*Q(256-4, 9)
    assert slope == Q(169, 9) and intercept == 3361 > slope*gap
    assert minimum > gap
    small, large = 2*gap**2, gap**2*slope
    assert (small, large) == (13122, 123201)
    assert small + large < d
    print("Strict upper bound for two or more orbits", small + large)

    # Independently test the two necessary size inequalities for every m
    # that could survive the crossing bound, at the smallest possible M.
    for m in range(int(minimum), int(small)+1):
        M = d - m
        assert m*M > gap**2*(m+M) or M*(m-gap) > gap**2*(slope*m-intercept)

    # The quartic selector needs the absence of both 2B and 4A.
    selector = [Q((p-32)*cubic(p,r), (256-32)*(-1913625)) for p,r in pairs]
    assert [i for i, value in enumerate(selector) if value] == [0, 2, 5]
    assert selector[0] == 1
    print("Quartic selector support on the full table: diagonal, 2B, 4A")

    # On a single orbit the signed weights can be averaged to uniform.
    values = {p: (3*p-16)**2 - 4 for p, r in pairs if p*r != 0}
    assert {p for p, cost in values.items() if cost < 0} == {5}
    assert values[13] + limit*values[5] == 162 > 0
    assert 3*1024*n == 752
    target = Q(752**2, d)
    assert target == Q(12032, 4189) < 4
    print("Isotropic squared deviation", target, "versus lower bound 4")


if __name__ == "__main__":
    main()
