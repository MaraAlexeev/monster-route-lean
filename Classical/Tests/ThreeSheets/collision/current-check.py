"""Arithmetic checks for the proposed lattice control, independent of period conventions."""
from fractions import Fraction as F
# Each pair has rank 24. Dimensions are for the complex weight-one Lie algebra.
D=lambda n:n*(2*n-1)
A=lambda n:n*(n+2)
E6,E8=78,248
cases={30:[[(16,D(16)),(8,E8)],[(8,E8)]*3],
       12:[[(11,A(11)),(7,D(7)),(6,E6)],[(6,E6)]*4]}
for h,pair in cases.items():
    for lattice in pair:
        assert sum(r for r,d in lattice)==24
        assert all(d==(1+h)*r for r,d in lattice)
        assert sum(d-r for r,d in lattice)==24*h
    print('Coxeter number',h,'dimension/rank',h+1)
eta=F(13,31)
assert (13*eta-31*eta**2)==0
assert 13-31*eta**2==F(234,31)
assert eta*(1-eta)==F(234,961)
print("Common-fiber coefficient cancels. Unrestricted coefficient",13-31*eta**2)
print("Genus-five signed restriction coefficient",eta*(1-eta))
