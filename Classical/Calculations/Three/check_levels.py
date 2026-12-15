# SPDX-License-Identifier: Apache-2.0
"""Cross-check three_levels by interpolation, modular reduction and rational-root divisibility."""
from fractions import Fraction as Q
from math import comb, gcd, isqrt

def det(H):
    (a,b,c),(d,e,f),(g,h,i) = H
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def co(c):
    A=5*c**4+80*c**3+280*c**2+88*c+96
    B=6*(c-24)*(150*c**3-6127*c**2+41314*c+131256)
    return A,B

def recurrence(c,k,verify):
    A,B=co(c)
    s=[196883-k,16407*c-2,1271*c**2+2310*c-4,93*c**3+465*c**2+900*c-8,
       (13*c**4+120*c**3+534*c**2+864*c)/2-16,
       (7*c**5+100*c**4+740*c**3+2720*c**2+3840*c)/16-32]
    H=[s[i:i+3] for i in range(3)]
    D=det(H)
    q=[-det([s[3:6] if i==j else H[i] for i in range(3)]) for j in range(3)]
    if verify:
        s.append(-sum(q[i]*s[i+3] for i in range(3))/D)
        s.append(-sum(q[i]*s[i+4] for i in range(3))/D)
        t=c/12
        a=2-2*t
        n=c*(24-c)/48
        def moment(j):
            return a**j+(k-1)*(-t)**j+sum(comb(j,i)*s[i]*(-t)**(j-i) for i in range(j+1))
        v=moment(7)-7*a*moment(6)/4+637*n**3*a/54+2513*n**2*a**3/36+301*n*a**5/12
        x=24-c
        J=c**3*(c-24)**3*(2*c-1)*(5*c-142)*(5*c+22)**3*(7*c+68)
        L=2*(x*x-55*x+748)*(k-1)-(2*x-1)*(5*x+22)*(7*x+68)
        assert 6144*D**2*v==J*L*(A*k+B)
    else:
        assert A*k+B==0
        w=48*(578*c-7)
        z=261*c**3+2968*c**2+5788*c+720
        assert q==[-A*D/w,z*D/w,-(c+6)*D/6]
        g,b,a = (v/D for v in q)
        return D/(a*a*b*b-4*b**3-4*a**3*g-27*g*g+18*a*b*g)

# First identity after clearing D^2 has degrees <=19,3. Second cleared
# by A*48*(578c-7) has degree <=14 in c. Run a few redundant points.
for t in range(1,29):
    c=Q(t,31)
    A,B=co(c)
    for k in range(2,8):recurrence(c,k,True)
    recurrence(c,-B/A,False)
print("Cleared polynomial identities verified.")

def divisors(n):
    n=abs(n)
    return {v for i in range(1,isqrt(n)+1) if n%i==0 for v in (i,n//i)}

ks=list(range(1,96257))
for p in range(67,410):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    good={-180%p}
    for x in range(p):
        a,b=co(x)
        assert a%p or b%p
        if a%p:good.add(-b*pow(a,-1,p)%p)
    ks=[k for k in ks if k%p in good]
print("Sieve",ks)
for k in ks:
    lead = 5*k+900
    const = 96*k-18900864
    g=gcd(lead,const)
    # Divide by common content only when it divides every coefficient.
    for u in (80*k-58362,280*k+1130172,88*k-5161680):g=gcd(g,u)
    top=divisors(const//g)
    for b in divisors(lead//g):
        for a in top:
            if b < 2*a < 47*b and gcd(a,b)==1:
                c=Q(a,b)
                A,B=co(c)
                if A*k+B==0:
                    print("root, k, product",c,k,recurrence(c,k,False))
