"""Exact checks of the three-sheet control, using Python integers and fractions.
A polynomial in t, z is stored as coefficients indexed by (degree in t, degree in z).
These calculations check algebraic identities only.
"""
from fractions import Fraction as Rat



class Polynomial(dict):
    def __init__(self, value):
        if isinstance(value, dict):
            super().__init__({ij:c for ij,c in value.items() if c})
        else:
            super().__init__({(0,0):value} if value else {})

    def __add__(self, other):
        out = self.copy()
        for ij,c in Polynomial(other).items():
            out[ij] = out.get(ij,0)+c
        return Polynomial(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + Polynomial(other)*(-1)

    def __rsub__(self, other):
        return Polynomial(other) - self

    def __mul__(self, other):
        out = {}
        for (i,j),c in self.items():
            for (k,l),d in Polynomial(other).items():
                ij=i+k,j+l
                out[ij]=out.get(ij,0)+c*d
        return Polynomial(out)

    __rmul__ = __mul__

    def __pow__(self,n):
        out=Polynomial(1)
        for _ in range(n):
            out=out*self
        return out

    def dt(self):
        return Polynomial({(i-1,j):i*c for (i,j),c in self.items() if i})

    def remainder(self, monic):
        deg = max(i for i,j in monic)
        assert {(i,j):v for (i,j),v in monic.items() if i==deg} == {(deg,0):1}
        out=self
        while out:
            n=max(i for i,j in out)
            if n<deg: break
            leading=Polynomial({(i-deg,j):v for (i,j),v in out.items() if i==n})
            out=out-leading*monic
        return out

    def at(self,x,y=0):
        return sum(c*x**i*y**j for (i,j),c in self.items())


t,z=Polynomial({(1,0):1}),Polynomial({(0,1):1})
N,D=t**3-5*t,t**2-1
P=N.dt()*D-N*D.dt()
F=N-z*D
assert P==t**4+2*t**2+5
assert P.at(1)==P.at(-1)==8
assert P.dt()==4*t*(t**2+1)
assert P.remainder(t**2+1)==Polynomial(4) and P.at(0)==5
# A degree-three map cannot have two distinct double roots over one value.
# All three preimages of infinity are simple poles.
print("Four simple, distinct finite branch values, none at the probe fiber.")

c=24
stress=Rat(c,2)
a,b,d=Rat(1,4),Rat(-1,2),Rat(1,6)
# Q(t) D^5 from the T-T pairing. Differentiate T(w) with respect to w.
numerator = stress*(a*D**5 + b*D*((t+1)**4+(t-1)**4)
                    + 4*d*((t+1)**5-(t-1)**5))
H=5*D**2+t*N*D+2*N**2
assert numerator == P*H
assert not (2*H-7*(t**2-5)*D**2).remainder(P)
assert P.remainder(t**2-5)==Polynomial(40)
print("Probe produces Q=P H/D^5. All four ramification zeros are simple.")
# On the three roots of F the response Q/(f')^2 is (5+t z+2z^2)/F'.
B=5+t*z+2*z**2
assert not (H-B*D**2).remainder(F)
assert not (P-D*F.dt()).remainder(F)
assert max(i for i,j in B)==1
print("The interpolation numerator has zero quadratic coefficient. Sheet sum = 0.")
assert F.at(0)==0 and F.remainder(t**2-5).at(3,0)==0
assert Rat(B.at(0),F.dt().at(0))==-1
assert (F.dt()-10).remainder(t**2-5).at(1,0)==0
assert B.remainder(t**2-5).at(0,0)==5
print("At z=0 the sheet responses are -1, 1/2, 1/2.")
# The two twist insertions are centered at separation 4 sqrt(q).
h=Rat(c,16)
pair=2*h/(2*c)
assert pair==Rat(1,16) and 16*pair==1
norm=Rat(3**3-3,12)*c
assert norm==48 and norm/4==12 and -norm/2==-24
print("Weight 3/2, stress coefficient 1/16, odd-state square 12, bra coefficient -24.")
# For b in H^0(K+4A), degree 2g+10, h^0=g+11. Subtract h^0(2A)=3.
for g in range(5,1001):
    assert (2*g+4) - (g+11-3)==g-4
print("Ward rank count checked for genera 5 through 1000 under the stated bundle dimensions.")
