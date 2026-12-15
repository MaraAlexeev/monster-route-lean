# SPDX-License-Identifier: Apache-2.0
"""Count all unrooted tree shapes with three to five leaves, by labels."""
from itertools import combinations_with_replacement as multi
from math import comb

labels = range(24)
pairs = list(multi(labels, 2))
def odd_one(t):
    return t.count(0) % 2

cubic = sum(odd_one(t) for t in multi(labels, 3))
quartic = sum(odd_one(a+b) for a,b in multi(pairs, 2))
quintic = sum(odd_one(a+(m,)+b) for a,b in multi(pairs,2) for m in labels)
assert (cubic, quartic, quintic) == (277, 6371, 185312)
d = 23 + cubic + quartic + quintic
assert d == 191983 < 196883
print('projective degree per variable', d)
D = d + comb(23,4)
B = 47+22*202+comb(22,2)*3+comb(22,3)*16
assert (D,B) == (200838,29824)
# Highest degree in the first two variables, including an alternating quintic.
h = 1 << (B.bit_length()-1)
assert (B & h) == h
assert max(D-B+h, D-h) < 196883
print('alternating term included, exponents', D-B+h, D-h)
