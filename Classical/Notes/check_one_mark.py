# SPDX-License-Identifier: Apache-2.0
"""Degree inequalities in OneMark.md. Does not check existence of the pencils."""
from fractions import Fraction as Q
from math import comb


def upper(label, constant, slope, start=2):
    assert slope < 0
    result = constant+slope*start
    assert result < 0
    print(label, "from order", start, "at most", result)
    return result


def pair(d, m):
    return 2*m*(2-Q(3,d))+(12-10*m)*Q(2,d)


def main():
    upper("1", 12+2, -12)
    upper("2", 24+2, -20)
    for h in [3,4,5,6,7,8,9,11]:
        assert upper(str(h),12*(h+1)+2,-(6*h+18)) == -22
    upper("10 to 9", 120+2, 2-72)
    for g in range(12,16):
        upper(f"{g} to 11",144+2, 2*(g-11)-84)
    H2, HC, C2 = 16, 19, 9
    HD = 31*H2-10*HC
    CD = 31*HC-10*C2
    D2 = 31**2*H2-2*31*10*HC+100*C2
    assert (HD,CD,D2) == (306,499,4496)
    w, e = 2+Q(HD,CD), Q(D2,CD**2)
    for s in (1,3):
        upper(f"{(s+31)//2} to 15",264,2+s*w+2*comb(s,2)*e-145)
    assert pair(6,3) < pair(6,2) == Q(10,3)
    assert upper("18 to 6",72+2+6*pair(6,2),
                 12+Q(4*comb(6,2),36)-47,3) == -6
    for a in (2,3):
        degree = 264-290+2+a+8*w+((4-12)+5*(4-2))*e
        print("Collision at order",a,"at most",degree)
        assert degree <= -Q(14461,249001)
    assert upper("18 to 3",36+2+13*pair(4,2),4-27,3) == -18
    assert upper("18 to 1",12+2+16*pair(3,2),2-12) == -Q(82,3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
