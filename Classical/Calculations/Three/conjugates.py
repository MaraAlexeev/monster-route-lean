# SPDX-License-Identifier: Apache-2.0
"""Independent modular test of the rationality step using only product of masses."""
def data(c,k,p):
    u=-(c+6)*pow(6,-1,p)%p
    v=261*c**3+2968*c**2+5788*c+720
    a=5*c**4+80*c**3+280*c**2+88*c+96
    b=48*(578*c-7)
    m0=196883-k
    m1=16407*c-2
    m2=1271*c*c+2310*c-4
    m3=93*c**3+465*c*c+900*c-8
    m4=(13*c**4+120*c**3+534*c*c+864*c)//2-16
    D=m0*(m2*m4-m3*m3)-m1*(m1*m4-m3*m2)+m2*(m1*m3-m2*m2)
    delta=u*u*v*v*b-4*v**3+4*u**3*a*b*b-27*a*a*b-18*u*v*a*b
    return D*b**3%p,delta%p

def reduced(p,k):
    f=[k*96-18900864,k*88-5161680,k*280+1130172,k*80-58362,k*5+900]
    if not f[4]%p: return True
    m=[-t*pow(f[4],-1,p)%p for t in f[:4]]
    # Interpolate numerator and denominator of degrees <=9 by differences.
    N=[0]*4
    D=[0]*4
    basis=[1,0,0,0]
    values=[data(c,k,p) for c in range(10)]
    for i in range(10):
        n,d=values[0]
        for j in range(4):
            N[j]=(N[j]+n*basis[j])%p
            D[j]=(D[j]+d*basis[j])%p
        values=[((n2-n1)%p,(d2-d1)%p) for (n1,d1),(n2,d2) in zip(values,values[1:])]
        basis=[(v+basis[3]*m[j]-i*basis[j])*pow(i+1,-1,p)%p for j,v in enumerate([0]+basis[:3])]
    for t in range(p):
        g=[(n-t*d)%p for n,d in zip(N,D)]
        if high_gcd(g,m,p):return True
    return False

def high_gcd(g,m,p):
    r=[-v%p for v in m]+[1]
    while True:
        while g and g[-1]==0:g.pop()
        if len(g)<3:return not g
        while len(r)>=len(g):
            x=r[-1]*pow(g[-1],-1,p)%p
            for i in range(1,len(g)+1):r[-i]=(r[-i]-x*g[-i])%p
            r.pop()
        r,g=g,r

ks=list(range(1,96257))
for p in (67,71,73,79):
    possible={r for r in range(p) if reduced(p,r)}
    ks=[k for k in ks if k%p in possible]
    print(p,sorted(possible),len(ks))
    if not ks:break
assert not ks
