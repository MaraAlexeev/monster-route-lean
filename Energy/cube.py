"""Exact test of the mixed cube, including the sign of the dual label.

Expand H in independent C variables. Each possible nonzero coefficient
has source rows a,a,k. Count its phases modulo p and reduce by Phi_p.
Also check the character table inverse by the same integer method.
"""
from itertools import product


def check(p):
    field = range(p)

    def evaluate(terms):
        counts = [0] * p
        for n in terms:
            counts[n % p] += 1
        assert len(set(counts[1:])) == 1
        return counts[0] - counts[1]

    support = set()
    for a, k, i, j, l in product(field, repeat=5):
        c = evaluate(b*k - d*a + b*i + b*j + d*l
                     for b, d in product(field, repeat=2))
        if c:
            assert c == p*p
            support.add((a, i, a, j, k, l))
    assert support == {(a, i, a, j, (-i-j) % p, a)
                       for a, i, j in product(field, repeat=3)}
    for a, b in product(field, repeat=2):
        c = evaluate(b*k - d*a for k, d in product(field, repeat=2))
        assert c == (p*p if a == b == 0 else 0)
    print(f"p={p}, {p**5} coefficients, {len(support)} summands")


if __name__ == "__main__":
    for p in (2, 3, 5, 7, 11):
        check(p)
