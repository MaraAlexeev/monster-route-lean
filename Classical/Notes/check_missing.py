# SPDX-License-Identifier: Apache-2.0
"""Exact trace and elimination checks for OneMissing.md, with v*v = b v and v*z = a z."""
from fractions import Fraction as Q

A = Q(13858, 3)
C, D = Q(10, 87), Q(788, 29)
assert (116 + 1798)**2 - 4 * Q(992, 3) * A == Q(-22017980, 9)
assert Q(992, 3) - 1798 + A == 3152
assert (116 * C, 116 * D) == (Q(40, 3), 3152)

# Order of monomials with common denominator 9: b^2 a, b a^2, a^3, a, b.
fifth = [0] * 5
for i in range(5):
    word = ('vzvvz' * 2)[i:i+5]
    for coeff, order in [(267, '12345'), (36, '14325'), (-198, '15324')]:
        x, y, m, s, t = [word[int(k) - 1] for k in order]
        if x+y == 'zz' or s+t == 'zz':
            fifth[0] += coeff
        elif m == 'z':
            fifth[1] += coeff
        else:
            fifth[2] += coeff
    for coeff, j in [(185, 1), (30, 2)]:
        if word[0] == word[j]:
            fifth[3 if word[0] == 'v' else 4] += coeff

assert fifth == [-126, 210, 441, 245, 30]
vzvz = [0, -116*9, 992*3, 40*3, 0]
vvzz = [0, 496*3, 148*3, 965, 0]
vzz = [0, 0, 899*9, 0, 0]
eq = [f - x - y + t for f, x, y, t in zip(fifth, vzvz, vvzz, vzz)]
assert eq == [-126, -234, 5112, -840, 30]

# Multiply by a, replace b*a by C + D*a^2, and compare coefficients in a^2.
p, q, r, s, t = eq
reduced = [p*C*C + t*C, 2*p*C*D + q*C + s + t*D, p*D*D + q*D + r]
assert reduced == [Q(60, 841)*x for x in [25, 2343-564*25, -564*2343]]
assert 564*C + D == 92
assert 564*C == Q(1880, 29)
assert Q(92**2, 564) == Q(23, 12)**2 / Q(47, 192)
assert Q(141, 24**2) == Q(47, 192) == Q(564, 48**2)
assert [48*x for x in (Q(23, 12), -Q(1, 24), Q(11, 24), Q(1, 48))] == [92, -2, 22, 1]
print('Nine times the fifth trace:', fifth)
print('Nine times the shifted trace:', eq)
print('Elimination in a^2:', reduced)
print('Only real possibility: a^2 = 1/564, b = 92 a')
