"""Finite cross-checks for PaperProof. No numerical modular evaluations or Lean.

Work over Z[z]/(1+...+z^(p-1)). Extract polar pairings directly from
the geometric expansions, before the two signs are combined. Compare
each orbit of a formal input coefficient under contragredience with
the divisor formula. This tests signs, phases, multiplicities and p=2.
"""

from fractions import Fraction
from math import gcd


def prime(n):
    return n >= 2 and all(n % i for i in range(2, int(n**0.5) + 1))


def scalar(coeff):
    assert len(set(coeff[1:])) == 1, coeff
    return coeff[0] - coeff[1]


def residues(p):
    checked = 0
    for r in range(1, p):
        ordinary = [0] * p
        for b in range(1, p):
            ordinary[r*b % p] += 1
            ordinary[-r*b % p] += 1
            ordinary[0] -= 2
        assert scalar(ordinary) == -2*p
        raw, predicted = {}, {}
        for a in range(1, p):
            u = r*a % p
            # Coefficients of x/(1-x)^2 and (q/x)/(1-q/x)^2.
            # All other terms beyond the constant have exponent >= 1.
            for step, sign in [(u, 1), (p-u, -1)]:
                for d in range(1, 1+(p-1)//step):
                    k = step*d
                    j = -k * pow(a, -1, p) % p
                    v = raw.setdefault((min(a, p-a), k), [0]*p)
                    for b in range(p):
                        v[(b*j + sign*d*r*b) % p] += d
            for k in range(1, p):
                v = sum(d for d in range(1, k+1)
                        if k % d == 0 and (d*r*a-k) % p == 0)
                key = min(a, p-a), k
                predicted[key] = predicted.get(key, 0) + 2*p*v
        for key in raw.keys() | predicted.keys():
            assert scalar(raw.get(key, [0]*p)) == predicted.get(key, 0)
            checked += 1
    return checked


def grids(n):
    H = {d: {(a, b) for a in range(0, n, d) for b in range(0, n, n//d)}
         for d in range(1, n+1) if n % d == 0}
    for d, S in H.items():
        assert len(S) == n and all(a*b % n == 0 for a, b in S)
        assert {(b, a) for a, b in S} == H[n//d]
        for e, T in H.items():
            if d % e == 0 and prime(d//e):
                assert len(S & T) * (d//e) == n
    # Test both signed readings in the SAME orthogonal coset B + <A>.
    labels = {(1+2*j) % (2*n): ((1+j) % n, -j % n) for j in range(n)}
    assert labels[1] == (1, 0) and labels[2*n-1] == (0, 1)


def energy(n):
    angles = [Fraction(j, n) for j in range(1, n) if gcd(j, n) == 1]
    return 6*sum(x*(1-x) for x in angles)/len(angles)


if __name__ == '__main__':
    for n in range(2, 257):
        grids(n)
    for p in (3, 5, 7, 13):
        assert energy(p) == 1 + Fraction(1, p)
        assert energy(2*p) == 1 - Fraction(1, 2*p)
    primes = [p for p in range(2, 44) if prime(p)]
    print('Orders 2 to 256 and the four odd prime energy pairs passed.')
    print(sum(map(residues, primes)), 'orbit coefficients passed for primes', primes)
