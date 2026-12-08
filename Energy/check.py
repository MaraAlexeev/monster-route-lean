"""Exact finite calculation for the strict ground energy bound. Python 3.9+."""

from collections import Counter
from functools import lru_cache
from math import gcd, lcm

# phi(d)^2 >= d/2, by checking each prime power factor.
units = {d: tuple(r for r in range(1, d) if gcd(r, d) == 1)
         for d in range(2, 2 * 24**2 + 1)}
orders = tuple(d for d in units if len(units[d]) <= 24)


def spectra(left=24, start=0):
    """Multisets of cyclotomic blocks, no trivial block, total degree 24."""
    if left == 0:
        yield ()
    for i in range(start, len(orders)):
        d = orders[i]
        size = len(units[d])
        if size <= left:
            for rest in spectra(left - size, i):
                yield (d,) + rest


@lru_cache(None)
def primitive_sum(d, k):
    """Sum of the kth powers of primitive dth roots, by subtraction."""
    total = d if k % d == 0 else 0
    return total - sum(primitive_sum(b, k) for b in range(1, d) if d % b == 0)


def quartic(blocks, k, sign):
    """24*26*28*30 times the spherical mean of P(<x, sign*g^k x>)."""
    a, b, c, d = (sum(primitive_sum(m, k*j) for m in blocks)
                  for j in range(1, 5))
    # Power traces of 2*sign*(g^k + g^(-k)).
    t = sign * 4*a
    u = 8*(b + 24)
    v = sign * 16*(c + 3*a)
    w = 32*(d + 4*b + 72)
    m2 = t*t + 2*u
    m3 = t**3 + 6*t*u + 8*v
    m4 = t**4 + 12*t*t*u + 12*u*u + 32*t*v + 48*w
    return m4 - 7*30*m3 + 14*28*30*m2 - 8*26*28*30*t


def reaches_one(gap, steps):
    """Unbounded sums of nonnegative increments, in units of 1/n."""
    reachable = {0}
    for i in range(1, gap + 1):
        if any(i - r in reachable for r in steps):
            reachable.add(i)
    return gap in reachable


def classify(blocks, verbose=False):
    n = lcm(*blocks)
    phases = [r*(n//d) for d in blocks for r in units[d]]
    a, rem = divmod(sum(r*(n-r) for r in phases), 4*n)
    if rem:
        return "nonintegral n*h"
    if a > n:
        return "already above one"
    if reaches_one(n-a, set(phases)):
        return "weight one occurs"
    for k in range(1, n+1):
        if n % k:
            continue
        for sign in (1, -1):
            value = quartic(blocks, k, sign)
            if value < 0:
                if verbose:
                    print(blocks, "n =", n, "n*h =", a, "power =", k,
                          "sign =", sign, "scaled mean =", value)
                return "impossible shell moment"
    raise ArithmeticError(f"Unresolved spectrum {blocks}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", action="store_true", help="print every negative mean")
    args = parser.parse_args()
    counts = Counter(classify(s, args.witnesses) for s in spectra())
    print(len(orders), "possible individual block orders")
    for name, count in sorted(counts.items()):
        print(f"{count:6d}  {name}")
    print(f"{sum(counts.values()):6d}  total spectra")
