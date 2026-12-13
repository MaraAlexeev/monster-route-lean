# SPDX-License-Identifier: Apache-2.0
"""Exact small checks accompanying TensorGeometry.md. Run python3 -B."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "AxisMoments"))
import mixed_maximum as traces


def counts(points, moments):
    assert len(set(points)) == len(points) == len(moments)
    ns = {h: traces.dot(traces.lagrange(points,h), moments) for h in points}
    assert all(n.denominator == 1 and n >= 0 for n in ns.values())
    assert all(sum(n*h**j for h,n in ns.items()) == m for j,m in enumerate(moments))
    return {h:int(n) for h,n in ns.items()}


def square(x):
    # Coordinates v_i=alpha_i(-1)^2 and X_i=e^alpha_i+e^-alpha_i, positive cycle sign.
    a,b = x[:3],x[3:]
    v,z = [],[]
    for i in range(3):
        j,k = (i+1)%3,(i+2)%3
        v.append(16*a[i]**2 + 8*(a[i]*(a[j]+a[k])-a[j]*a[k]) + b[i]**2)
        z.append(2*(12*a[i]+4*sum(a))*b[i] + 2*b[j]*b[k])
    return tuple(v+z)


def times(x,y):
    sums = square([u+v for u,v in zip(x,y)])
    return tuple(Q(s-a-b,2) for s,a,b in zip(sums,square(x),square(y)))


def planes():
    actual = {x for x in product(range(5), repeat=6)
              if all(v%5 == 0 for v in square(x))}
    expected = {(0,)*6}
    for a,b in product([1,-1], repeat=2):
        r = (Q(1,6),)*3 + (a,b,a*b)
        assert square(r) == tuple(10*x for x in r)
        assert 4*sum(r[:3]) == 2
        w = (1,-1,0,3*a,-3*b,0)
        assert times(r,w) == tuple(7*x for x in w)
        lift = tuple(486*x for x in r)
        assert all(x.denominator == 1 for x in lift)
        expected.update(tuple(t*int(x)%5 for x in lift) for t in range(1,5))
    assert actual == expected and len(actual) == 17
    pairs = [(x,y) for x,y in product(actual, repeat=2)
             if 4*sum(x[:3]+y[:3])%5 == 972%5]
    keep = [(x,y) for x,y in pairs if {x[0],y[0]} <= {0,1}]
    assert (len(pairs),len(keep)) == (56,8)
    print("Square zero on one plane:",len(actual),"normalized on two:",len(pairs),
          "passing energy residues:",len(keep))


def residue(x):
    return x.numerator * pow(x.denominator,-1,5) % 5


def spectra():
    # Projection squared lengths outside the three plane lines.
    ns = counts([Q(0),Q(1,3),Q(1),Q(4,3)],
                [4**k*(Q(98280,comb(11+k,k))-3) for k in range(4)])
    u,v,w,z = ns.values()
    assert (u,v,w,z) == (24948,62208,8448,2673)
    fixed = {0:u+w//2+253+3, Q(1,15):v+2*z//3, Q(2,5):w//2+44,
             Q(2,3):z//3, Q(7,5):2, 2:1}
    assert sum(fixed.values()) == 98580
    kac = {Q((6*r-5*s)**2-1,120) for r in range(1,5) for s in range(1,6)}
    assert {residue(2430*h) for h in kac} == {0,2}
    low = sorted(h for h in kac if h <= Q(5,8))
    # Add the two omitted stresses back to the transverse moments.
    full = [m+2**k+0**k for k,m in enumerate(traces.moments(Q(4,5))[:6])]
    other = counts(low,[m-sum(n*h**k for h,n in fixed.items())
                        for k,m in enumerate(full)])
    assert sum(other.values()) == 98304
    ref = {0:57478, Q(1,15):129168, Q(2,5):8671, Q(2,3):1566, 2:1}
    assert [sum(n*h**k for h,n in ref.items()) for k in range(6)] == full

    def n2(table):
        return sum(n for h,n in table.items() if residue(2430*h) == 2)

    assert (n2(fixed)+n2(other),n2(ref)) == (140964,137839)
    print("Fixed:",fixed,"\nTwisted:",other)
    print("Multiplicity at 2:",n2(fixed)+n2(other),"versus",n2(ref))


def control():
    first,extra = 8671,129168
    adjust = 65628-2*(first+extra)
    assert adjust % 5 == 0 and 2*(first+extra)+adjust == 32814*2
    assert 196884 == 32814*6
    assert (66150-2-first,196884-66150-extra) == (57477,1566)
    ca = Q(5*66150-2*first,14)
    cb = Q(-66150+6*first,14)
    assert (residue(ca),residue(cb)) == (2,4)
    assert residue(Q(5,3)/5) and 4860*5%25 == 0
    print("Frobenius example: cubic 5/3 is nonzero mod 25")


def constants():
    d,A = 196883,Q(13858,3)
    assert A == 4620-Q(2,3) and 2*899 < A
    assert 899+(A-899)/d < 30**2
    assert 899**2 < A*Q(845,3)
    for t in (Q(845,3),-Q(1,3)):
        assert t*t == (Q(496,3)+116)*t+Q(965,9)-Q(40,3)
    for t in (Q(155,3),-Q(7,3)):
        assert t*t == (Q(496,3)-116)*t+Q(965,9)+Q(40,3)
    assert {2*t-A for t in (Q(845,3),-Q(1,3))} == {-4056,-4620}
    assert 4056 == 2**3*3*13**2 and 4620 == 2**2*3*5*7*11
    assert 137417280 == 2**6*3*5*7*11**2*13**2
    assert 11106 == 81+66150//6 and 11106%5 == 1
    print("Spectral and lifting constants verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    constants()
    planes()
    spectra()
    control()
