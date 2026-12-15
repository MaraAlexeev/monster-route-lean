# SPDX-License-Identifier: Apache-2.0
"""Exact verification of the rational computations in PottsFromTraces.md.
Run with python3 -B potts_check.py. No third-party dependencies.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

a,b,h,t=Q(1,15),Q(2,5),Q(2,3),Q(1,15)
n=1566
c=12*t
def solve(rows,nvar):
    """Solve an overdetermined linear system, demanding full column rank."""
    M=[list(map(Q,row)) for row in rows]
    for i in range(nvar):
        k=next(k for k in range(i,len(M)) if M[k][i])
        M[i],M[k]=M[k],M[i]
        M[i]=[v/M[i][i] for v in M[i]]
        for j in range(len(M)):
            if i!=j:
                M[j]=[u-M[j][i]*v for u,v in zip(M[j],M[i])]
    assert all(not any(row) for row in M[nvar:])
    return [row[-1] for row in M[:nvar]]

energies=(0,a,b,h,2)
def moments(c):
    return (196884,16407*c,1271*c**2+2310*c,93*c**3+465*c**2+900*c,
        (13*c**4+120*c**3+534*c**2+864*c)/2,
        (7*c**5+100*c**4+740*c**3+2720*c**2+3840*c)/16)
# Check the polynomial in the charge at six points (degree at most five).
poly=[1]
for z in energies:
    poly=[v-z*w for v,w in zip([0]+poly,poly+[0])]
for C in map(Q,range(6)):
    assert sum(p*m for p,m in zip(poly,moments(C)))==C*(C-24)*(5*C-4)*(105*C**2-784*C+2652)/1200
assert 784**2<4*105*2652
totals=moments(c)
assert solve([[v**i for v in energies]+[rhs] for i,rhs in enumerate(totals)],5)==[57478,129168,8671,n,1]

def phi(x,y):
    return (1,(x+y)*Q(1,2),(x*x+y*y)*Q(1,2),x*y,(x**3+y**3)*Q(1,2),
            x*y*(x+y)*Q(1,2),(x-y)**4,x*y*(x-y)**2)
def row(l):
    R=l*(2-l)
    return (4620,900*l+3720*t,
        50*l**2+1368*l*t+332*l+2880*t**2+312*t,
        332*l**2+1368*l*t-232*l+2880*t**2+312*t,
        -2*l**3+108*l**2*t+48*l**2+1512*l*t**2+864*l*t+152*l+2160*t**3+648*t**2+96*t,
        50*l**3+516*l**2*t+48*l**2+1512*l*t**2+48*l*t-56*l+2160*t**3+648*t**2+96*t,
        R*(72+108*R),R*(8-40*l+36*l**2+168*t+72*t*l+288*t**2))

# Demand full rank of the combined system before reading off the row.
for l in (a,b,h):
    pairs=[(0,l),(2,l)]+list(combinations_with_replacement((a,b,h),2))
    weights=solve(zip(*( [phi(i,j) for i,j in pairs]+[row(l)] )),8)
    print('Full block masses',l,*(str(w) for w in weights))
    if l==a:
        assert weights[2]==Q(13328,9) and weights[6]==Q(232,9)
    if l==b:
        assert weights==[Q(6896,5),Q(4,5),2856,0,384,0,0,0]
    if l==h:
        assert weights==[Q(5288,9),Q(20,9),Q(16744,9),Q(19136,9),0,0,0,Q(392,9)]

f0=24-c
m0=Q(2)*h*h/c + Q(2)*(2-h)**2/f0
delta=Q(392,9)
sigma=Q(2654,9)
assert m0*n==1980 and sigma+delta==Q(3046,9)
assert (sigma-m0)*n/57477==8

def coeffs(v):
    # Entry variables are squared Frobenius masses on AA, AD (one order),
    # DD, HH, and optionally CH (one order).
    m=(26*v+204*t)/282
    d=9*v*(6-v)*Q(1,564)
    g=(7*v*v+(72*t-10)*v+24*t+288*t*t)/564
    return (1,m,g+d/2,d)
def col(x,y):
    return (1,(x+y)*Q(1,2),(x*x+y*y)*Q(1,2),(x-y)**2)
def off(x,y): return [2*w for w in col(x,y)]
def blocks(v):
    return solve(zip(col(a,a),off(a,b),col(b,b),col(h,h),coeffs(v)),4)
for v in [0,1,6]: # Three evaluations suffice for the quadratic.
    assert blocks(v)[2]==(v-6)*(33*v+40)*Q(1,1504)
u=Q(377,423)
assert blocks(6)==[1-u,0,0,u]
special=solve(zip(col(a,a),off(a,b),col(h,h),off(0,h),coeffs(2*h)),4)
assert special[2:]==[Q(4,1269),Q(49,846)]
tau=special[2]
print('Corrected CH squared masses',*(str(w) for w in special))
assert 282*u==sigma-delta
assert 52+(899-Q(155,3))*(8+delta)/Q(13858,3)<62
alpha=Q(10,9)
m1=n*(4*h*(1980-sigma-delta)-2*alpha*(n-1)+h*delta)
assert m1==1454408
assert m1/(2*h*564*tau)==Q(4908627,8)
assert (m1-6*564*u)/(2*h*564*tau)==612306
gamma=6*564*u/n
assert gamma==Q(52,27)
print('Weighted trace',m1,'and six-space coefficient',gamma)
# Evaluate the affine identities at a basis of the affine plane (A,J).
for A,J in [(0,0),(1,0),(0,1)]:
    G,B=solve([[3*h,-2*h,2*h*A-(2*alpha+gamma)*(1+J)/2],
               [3*h,-6*h,-2*h*A+2*alpha-gamma-4*alpha*J]],2)
    assert A-B==Q(8,9)*(1-J)
    assert Q(9,4)*G==3*A-J-Q(11,3)
assert (3*990-1-Q(11,3)*783,3*4-1)==(98,11)
assert 98**2==10*98+11+11*783
lam=Q(4,9)+Q(1,3)*Q(100,9)
r,s,v=Q(5,32),Q(9,64),Q(9,32)
assert r*r*c/2+s*s*lam+2*v*v==Q(1,4)
assert c*r**3+Q(3,2)*s**3*lam**2+6*v*v*(r*h+s*lam)+Q(4,3)*v**3*Q(10,3)==Q(1,2)
print('Mixed identity, matrix constants, and peak test passed.')

# Final two sections. Check the stress action, commuting slices and rank.
assert 4*r*r*c/2 + 2*h*h*v*v == Q(7,64)
assert Q(1,16)-Q(7,64)+3*Q(1,64) == 0
scalar = r*h + s*Q(4,27)
assert scalar == Q(1,8)
assert scalar+4*s+v*h*Q(10,3) == Q(21,16)
assert scalar+4*s-v*h*Q(10,3) == Q(1,16)
assert v*h == Q(3,16)
assert 306936*31671//2 == 4860485028
assert 4860485028+920808 == 4861405836
assert Q(6896+4,10) == 690
mD=2*b*b/c + 2*(2-b)**2/(24-c)
assert mD == Q(18,29)
assert (690-mD)*8671/57477 == 104
assert 52+(899-Q(155,3))*104/Q(13858,3)==Q(924,13)<72
assert 57478+1+8671==66150 and 129168+1566==2*65367
assert 66150-65367==783
print('Axis count, compression, faithfulness estimates and rotation trace verified.')
