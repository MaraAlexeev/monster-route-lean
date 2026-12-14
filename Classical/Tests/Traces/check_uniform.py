"""Exact small scalar checks for UniformControl.md."""
from fractions import Fraction as F

N = 196883
A = F(13858, 3)
assert F(92**2, 564) < 6**2
assert F(-7, 3) > -19
assert A - 2*19 - 40 > 3*1500
assert N+2 - A/10 > 3*65000
assert 4*40*A/10 == 4**2*A
assert F(4, 3)*2*6**2 == 96 < 1500 and F(8, 3) < 65000
assert 886*887//2 <= 2*N+1 < 887*888//2 == 393828
assert 393828 - (N+1) == 196944 > N
assert 2*886 == 1772 < N-886 == 195997
print("UniformControl scalar checks passed")
