# SPDX-License-Identifier: Apache-2.0
"""Exact rational checks for the two extra conditional bounds in RowThresholds."""
from fractions import Fraction as R
for m2, target, percent in [(R(10),122009,7), (R(320,39),129472,9)]:
    v = (m2-R(2,3))**2/(m2-R(1,3))
    assert v < 10
    assert (1-1/(3*m2))/2 - (1+2/(3*m2))/(3*m2-2) > R(2,5)
    # H on the diagonal. Box derivatives in b and v bounded separately.
    assert 6171 - 72*10 - R(73,18)*10 > 5400
    assert -R(76897,54) - R(73,18)*10 > -1500
    assert 5400*R(2,5) > 1500
    H = 35014 + (6171-R(76897,54))*v + (-36-R(73,18)+R(95777,23328))*v*v
    assert target < 196882-H < target+1
    assert 100627+5*61008*R(percent,100) < target
    print("Ceiling squared",m2,"implies k+5*tail >=",196882-H,"and rules out",percent,"% leakage.")
