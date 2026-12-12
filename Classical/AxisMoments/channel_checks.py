"""Arithmetic checks for LocalDisturbance and ReversedDirections.

Run python3 -B channel_checks.py. No external libraries are required.
These computations test arithmetic only. The all-grades proof uses the
partition argument in the note, independent of the truncation below.
"""
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Use Python without -O so assertions run")


def coefficients(parts, limit):
    """Partitions with 24 colors, at most once per colored part."""
    counts = [1] + [0] * limit
    for size in parts:
        for total in range(limit, size - 1, -1):
            counts[total] += sum(comb(24, copies) * counts[total - size * copies]
                                 for copies in range(1, min(24, total // size) + 1))
    return counts


H = 256
odd = coefficients(range(1, H+1, 2), H)
any_size = coefficients(range(1, H+1), H)
assert comb(24, 2) + 1 + 24 == 301 < 4096
# Check Euler's identity by multiplying the two signed/unsigned series.
for h in range(H + 1):
    assert sum((-1)**j * odd[j] * any_size[h-j] for j in range(h+1)) == int(h == 0)
    first = (-1)**h * odd[h] + 24 * int(h == 1)
    second = first + (4096 * any_size[h-2] if h >= 2 else 0)
    assert second > 0 if h != 1 else second == 0
    if h >= 3 and h % 2:
        assert odd[h] <= 301 * any_size[h-2]
    if h in (2, 3):
        dim, traces = {2: (196_884, (276, 4_372)),
                       3: (21_493_760, (-2_048, 96_256))}[h]
        assert (first, second) == traces
        losses = tuple((dim - tr)//2 for tr in traces)
        assert all(dim-2*m == tr for m, tr in zip(losses, traces))
        assert losses == {2: (98_304, 96_256), 3: (10_747_904, 10_698_752)}[h]
        print("grade", h, "traces", traces, "losses", losses)
print("Tested product expansions through grade", H)
assert 196_884 - F(196_884 + 2*783, 3) == 130_734
assert (196_884 - 276)//4 == 49_152

d = 196_883
A = F(13_858, 3)
a = F(7, 13_858)
b = 899/A
assert 0 < a < b < 1
cap = d/(2*(1-b))
assert 122_229 < cap < 122_230
assert d-122_229 == 74_654
assert 85_299 + (1+a)*85_299**2/d - a*85_299 > cap


def excess(n, k, u, v, w):
    assert u > v >= 0 and u+v == 4*w
    return (((1+a)*(u*n+w*k)**2 - (1-b)*(v*n+w*k)**2)/d
            - a*(u*u*n+w*w*k) - b*(v*v*n+w*w*k) - F(u*u-v*v, 2)*n)


for data, answer in [
    ((62_780, 74_654, 48, 4, 13), F(72921875824, 104938639)),
    ((62_932, 74_654, 4, 0, 1), F(3139098800, 1364202307)),
    ((96_257, 4_698, 4, 0, 1), F(4998979552, 1364202307)),
    ((98_304, 394, 4, 0, 1), F(2190688432, 1364202307)),
]:
    assert excess(*data) == answer > 0
    print("excluded (n,k)", data[:2], "positive difference", answer)
assert F(644, 3) > 899**2/A
rank = A**2/(F(644, 3)*16+F(2050, 9)-8*899**2/A)
assert rank == F(665337006178, 70553995) > 9430 > 2*4697
print("slice rank at least", rank)
