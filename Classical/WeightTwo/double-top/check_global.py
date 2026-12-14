"""Check the scalar estimates and interpolation data in Global.md using rationals."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

D = 196884
d = D - 2
mu = F(D - 25, 24*d)
assert F(2, d) < F(1, 300)**2
assert mu - F(3, d) - F(1, 300*576) > F("0.0416")
lower = 8 * (1 - F("0.9584")/576)**2

def exp_below(x, k):
    return sum(x**j/factorial(j) for j in range(k+1))

def cosh_above(x):
    # For 0 < x < 1 the omitted terms have successive ratios below 1/2.
    assert 0 < x < 1
    return sum(x**(2*j)/factorial(2*j) for j in range(7)) + 2*x**14/factorial(14)

log24 = F("3.17806")
assert exp_below(log24, 20) > 24
assert exp_below(F(5,2), 10) > 10
for H, G, exponent, power in [
    (F(1270,161), 2_952_000, F(".21199"), 20),
    (F("2.81")**2, 3_100_000, F(".201855"), 3),
]:
    N = G-31
    arg = 1 + 2*(lower-H)/(H-F(1,3))
    assert arg > cosh_above(exponent)
    margin = N*exponent - d*log24
    assert margin > F(5,2)*(power+8)
    assert 16*d*(10**power + 1) < 10**(power+8)
    print("G =", G, "N =", N, "log margin >", float(margin), "test >", 10**power)

table = Path(__file__).resolve().parents[1]/'free-points'/'currents.txt'
if table.exists():
    dims = [int(l.split()[1]) for l in table.read_text().splitlines()
            if l.strip() and not l.startswith('#')]
    assert len(dims) == 70 and len(set(dims)) == 29 and 0 < min(dims) <= max(dims) < D
    print("Current dimensions:", sorted(set(dims)))
for m in range(2, 31):
    # Only K_1^m, K_2 K_1^(m-2), ..., K_m are needed.
    for k in range(1, m+1):
        def p(t):
            return (D+(3**k-1)*t) * (D+2*t)**(m-k)
        assert p(D) == 3**m * p(0)
print("Passed")
