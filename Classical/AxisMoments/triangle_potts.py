# SPDX-License-Identifier: Apache-2.0
"""Finite checks for TriangleToMoonshine.md, Python standard library."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from mixed_maximum import R, moments, lagrange, dot
from thermal_test import multiplier
from triangle_spectra import reduced, single_axis, moments as mixed_moments


def kac(m):
    return sorted({Q(((m+1)*i - m*j)**2-1, 4*m*(m+1))
                   for i in range(1,m) for j in range(1,m+1)})


def pair():
    # Coordinates in the orthogonal basis p, b, x of the two-state test.
    def times(u, v):
        i, j, k = u
        r, s, t = v
        return (2*i*r+Q(9,50)*k*t, Q(6,5)*j*s+Q(4,5)*k*t,
                Q(2,5)*(i*t+r*k)+Q(24,25)*(j*t+s*k))

    def inner(u, v):
        return sum(a*b*w for a,b,w in zip(u,v,(Q(2,5), Q(27,125), Q(9,50))))

    def lin(u, v, c, d):
        return tuple(c*i+d*j for i,j in zip(u,v))

    s = (Q(2,5)-Q(4,25))/(Q(16,5)-Q(4,5))
    assert s == Q(1,10)
    p, q, r = (1,0,0), (s,1,1), (s,1,-1)
    a = (1,Q(5,3),0)
    assert inner(a,a) == 1 and times(a,a) == lin(a,a,2,0)
    for u,v,w in ((p,q,r),(q,r,p),(r,p,q)):
        assert inner(u,u) == Q(2,5) and inner(u,v) == Q(1,25)
        assert times(u,u) == times(a,u) == lin(u,u,2,0)
        uv = times(u,v)
        assert times(u,uv) == lin(uv,u,Q(2,5),8*inner(u,v))
        assert times(v,uv) == lin(uv,v,Q(2,5),8*inner(u,v))
        assert w == lin(lin(u,v,1,1),uv,1,-5)
    print("The two-state test gives the three vertices at overlap 1/25")


def extension():
    a = Q(1,30)
    counts = single_axis(mixed_moments())[0]
    # The previous script removed T. Restore a-p and the 2/5 line,
    # then remove the complementary stress omega-p at zero.
    counts[Q(2,5)] += 1
    base = [(h,d) for h,d in counts.items() if d]
    assert dict(base) == {0:57477, Q(1,15):129168, Q(2,5):8671, Q(2,3):1566}
    # Independent single-maximum check. No parity input is needed.
    low = [h for h in kac(5) if h <= 1]
    assert sum(low) == Q(217,120)
    correction = Q(7,2)+7*a
    assert correction == Q(56,15)
    target = moments(Q(4,5))
    system = [[h**k for h in low]+[target[k]] for k in range(6)]
    system.append([h**7-correction*h**6 for h in low]+[target[7]])
    assert [row[-1] for row in reduced(system)] == [dict(base).get(h,0) for h in low]
    grade2 = base + [(0,1),(2,1)]
    desc = base + [(h+1,d) for h,d in base if h] + [(0,1),(3,1)]
    labels = kac(5)
    assert labels == [Q(i,120) for i in (0,3,8,15,48,63,80,168,195,360)]
    tests = [(lambda h: Q(1), 21493760), (lambda h: h-3*a, 0)]
    for t in range(2,10):
        coef = multiplier(26-2*t)
        target = -coef[1]*sum(d*R(t,a,h) for h,d in grade2)-coef[3]*R(t,a,0,0)
        tests.append((lambda h, t=t: R(t,a,h,3), target))
    rows = reduced([[f(h) for h in labels]+[n-sum(d*f(h) for h,d in desc)]
                    for f,n in tests])
    assert sum(d for _,d in desc) == 336289
    answer = [5420042, 0, 13449618, 0, 1666833, 0, 612306, 8671, 0, 1]
    assert rows == [[int(i == j) for j in range(10)]+[u] for i,u in enumerate(answer)]
    grade3 = desc + list(zip(labels,answer))
    for t in (10,11,13):
        coef = multiplier(26-2*t)
        assert (sum(d*R(t,a,h,3) for h,d in grade3)
                + coef[1]*sum(d*R(t,a,h) for h,d in grade2)
                + coef[3]*R(t,a,0,0)) == 0
    print("Grade-three primary counts in Kac order:", answer)
    return 1 + counts[0] + counts[Q(2,5)] + 1


def rotations(single):
    tau = (3*single-196884)//2
    assert tau == 783 and 3*single-196884 == 2*tau
    # eta ratio: (1-q)^12 (1-q^2)^12 through q^2.
    assert 12*11//2-12 == 54
    traces = (0,54,783)
    pairs = [(u,v) for u,v in combinations_with_replacement(traces,2)
             if 9*22410 == 196884+4*tau+2*(u+v)]
    assert pairs == [(54,783)]
    assert 27*22410 > 196884+26*max(traces)
    print("Other two order-three traces:", pairs[0])


def maximum():
    nodes = kac(4)
    m = moments(Q(7,10))
    mult = [dot(m, lagrange(nodes,h)) for h in nodes]
    assert nodes[-1] == Q(3,2)
    assert mult == [51053,91392,47634,4864,1938,1]
    assert Q(8,1)/Q(4,5) == 10
    print("Charge 7/10 forces one transverse state at energy 3/2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    pair()
    rotations(extension())
    maximum()
