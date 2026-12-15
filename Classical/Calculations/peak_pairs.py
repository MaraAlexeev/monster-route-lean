# SPDX-License-Identifier: Apache-2.0
"""Exact contractions of the proposed reference peak moment for a 4B pair."""
from fractions import Fraction as F

count, m2 = 13_571_955_000, 3_105_000
alpha, beta = F(88128, 49), F(28296, 49)
mu = F(3, 7)
peak = 15 * mu
trace = peak + 1938 * mu
cross = 833 * mu**2
assert (trace, cross) == (837, 153)

# d=(v,x)^2 and h=U(v,v,x,x). Each capital S is a sum over unoriented lines.
Sd1d2 = alpha/3
Sd1h2 = alpha*trace/3 + beta*cross
Sh1h2 = alpha*(trace**2+2*cross)/3 + beta*(38*cross + 153*trace)

def mixed_six(rho):
    """Sum d1^2*(z,x)^2 for unit z perpendicular to v1 with C_v1 z=rho*z."""
    return (540*3 + 360*(peak+6*rho) + 260*(9*rho**2 + 6*peak*rho))/(15*343)

Sd1squared = alpha + beta*peak
Sd1cubed = (540 + 360*peak + 260*peak**2)/343
assert Sd1cubed + 1938*mixed_six(mu) + 2432*mixed_six(F(0)) == Sd1squared
Sd1squared_h2 = 833*mu*mixed_six(mu) + (trace - 833*mu)*mixed_six(F(0))
D, C, B = F(1,49), F(1,784), F(9,49)
total_D = (Sd1squared-1-C*(m2-1))/(D*(D-C))
DB = (Sd1squared_h2-C*Sd1h2)/(D*(D-C)*B)
DA = total_D-DB
Sl1l2 = count+2*m2*(196-trace/B)+196**2*Sd1d2+Sh1h2/B**2-392*Sd1h2/B
AA = Sl1l2-4*DA-2*162
assert (total_D, DB, DA, Sl1l2, AA) == (3968055, 3898440, 69615, 278784, 0)

# Recover the remaining rows as another consistency check.
total_C = (m2-1-D*total_D)/C
total_B = (trace*m2-peak-3*B*total_D-F(5,4)*B*total_C)/B
total_A = count-1-total_B-total_C-total_D
CC = Sd1d2/C**2
CB = (Sd1h2/B-F(5,4)*C*CC-D*DB)/C
CA = total_C-CC-CB
BB = Sh1h2/B**2 - F(25,16)*CC - F(5,2)*CB - 6*DB
BA = total_B-BB-CB-DB
grid = ((AA, BA, CA, DA, 1), (BA, BB, CB, DB, 0), (CA, CB, CC, 0, 0),
        (DA, DB, 0, 0, 0), (1, 0, 0, 0, 0))
assert all(x >= 0 and x == int(x) for row in grid for x in row)
assert list(map(sum, grid)) == [total_A, total_B, total_C, total_D, 1]
for label, row in zip("ABCDE",grid):
    print(label, *map(int,row))

def station(z):
    return (15*z+1)*(9*z+2)/(21*z*(1+z))

def cubic_squared(z):
    return (12*z+2)**2/(81*z)

assert station(F(1,48)) == peak and cubic_squared(F(1,48)) == 3
assert station(F(5,72)) == F(189,55) and cubic_squared(F(5,72)) == F(578,405)
assert 38/mu - 2 - 6/mu**2 == 54
assert F(7,9)*(54*mu - F(2,7) - F(9,14)*54) == F(-83,9)
print("A,A =", AA, "D,A =", DA, "threshold squared =", cubic_squared(F(5,72)))

# z=B*r and t=B*s, where B²=a. Include the y line separately.
def spectral_check(a, spectrum, roots):
    assert [1 + sum(n*r**i for r,n in spectrum) for i in range(4)] == [
        1105, 0, 54/a, -F(83,9)/a]
    for s in roots:
        assert (2*s+1)*(6*a*s**2-9*a*s/2+1) == 0
        u = (45*a**2*s**4+18*a*s**2+12*a*s+3+27*a/2)/(7*(1+a*s**2)**2)
        for r,n in spectrum:
            h = (1+a*(3*s**2+9*r**2+(6*s+F(9,2))*r))/(7*(1+a*s**2))
            if not n and s == F(2,3):
                assert h == -F(1,16)
                continue
            assert -1 <= r <= F(1,2) and 0 <= h <= u
            if u == peak:
                assert h in (0,mu)
        print("B² =", a, "t/B =", s, "u =", u)

spectral_check(F(3), [(F(-1,12),576),(F(-17,36),0),(F(1,9),513),(F(-2,3),15)],
               [F(-1,2),F(1,12),F(2,3)])
spectral_check(F(1), [(F(-2,3),57),(F(-1,6),184),(F(1,3),203),(F(0),660)], [F(-1,2)])

assert 38/mu-2 == F(260,3)
assert F(7,9)*(F(260,3)*mu - F(2,7) - F(9,14)*F(260,3)) == -F(44,3)
rs = [(F(-1,12),1024),(F(1,9),891),(F(-2,3),22)]
assert [1+sum(n*r**i for r,n in rs) for i in range(4)] == [1938,0,F(260,9),-F(44,9)]
energies = [((54*r*r+9*r+F(8,5))/49,n) for r,n in rs]
assert [h for h,n in energies] == [F(1,40),F(1,15),F(2,5)]
assert F(7,5)**2+sum(h*h*n for h,n in energies) == 7*(F(4,5)+F(4,5)**2)
formal = [(F(k,6),m) for k,m in zip((-5,-2,-1,1,2,0),(34,13,866,796,130,98))]
for a, data in ((F(1),formal),(F(3),rs)):
    c = F(196,5)/(4+15*a)
    assert [1+sum(n*r**i for r,n in data) for i in range(5)] == [
        1938,0,F(260,3)/a,-F(44,3)/a,(F(52,9)+F(44,3)*a)/a**2]
    energies = [((18*a*r*r+3*a*r+F(8,5))/(4+15*a),n) for r,n in data]
    assert all(0 <= h <= F(7,5) for h,n in energies)
    assert F(7,5)**2+sum(h*h*n for h,n in energies) == 7*(c+c**2)
    print("One peak test. B² =",a,"charge =",c)
