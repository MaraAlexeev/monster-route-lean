# SPDX-License-Identifier: Apache-2.0
"""Exact elementary checks on the divisor and multiplicity calculations."""
from math import comb, isqrt

h2 = 20
adj_sq, adj_member = h2 - 1, h2 - 2
lam = 11, -1
kap = adj_sq + 2*adj_member, -(1 + 2*2)
delta = tuple(12*x-y for x, y in zip(lam, kap))
assert kap == (55, -5) and delta == (77, -7)
assert delta[0] == 24 + 1 + (h2-4) + 4*10 - 4
assert tuple(12*x - 2*y for x, y in zip(lam,delta)) == (-22, 2)
print("lambda, kappa, delta in (xi, H_p)", lam, kap, delta)

def maximum_mult(k, minimum_genus):
    return (1 + isqrt(1+4*(h2*k*k + 2 - 2*minimum_genus))) // 2

for geometric_floor in (0, 2):
    m = [maximum_mult(k, geometric_floor) for k in range(1, 8)]
    print("geometric genus >=", geometric_floor, ":", m)
    if geometric_floor == 0:
        assert all(y <= 5*k for k,y in enumerate(m,1))
        assert [k for k,y in enumerate(m,1) if y==5*k] == [1]
    else:
        assert all(2*y <= 9*k for k,y in enumerate(m,1))

for b in range(22,29):
    a, m = b-20, 2*b-22
    print("weight",b,"degree",a,"multiplicity",m,"twice excess",2*m-9*a)
    assert (2*m > 9*a) == (b < 28)
assert 2 + 10*a*a - comb(m+1,2) == 47
