"""Exact numerical checks of the two lattice tests. No lattice files required."""
from fractions import Fraction as Q
from math import prod
if not __debug__: raise RuntimeError('Enable assertions')

def first_shell(n):
    # Dimension 24 or 48. Triangularly cancel low q-powers in the E4, Delta basis.
    def product(a,b):
        return [sum(a[k]*b[j-k] for k in range(j+1)) for j in range(4)]
    def power(a,k):
        ans=[1,0,0,0]
        for _ in range(k): ans=product(ans,a)
        return ans
    E4=[1]+[240*sum(b**3 for b in range(1,j+1) if j%b==0) for j in range(1,4)]
    Delta=[0,1,-24,252]
    theta=power(E4,n//8)
    for j in range(1,n//24+1):
        basis=product(power(Delta,j),power(E4,n//8-3*j))
        theta=[a-theta[j]*b for a,b in zip(theta,basis)]
    return theta[1+n//24]

def p(t,s):
    return t*(s*s-t)*prod((t-a*a)**2 for a in range(1,s//2+1))

def check(n,s,sign_pairs,levels,twisted):
    # For fixed |x|^2=s and y on the uniform sphere of radius sqrt(s)
    # E[(x,y)^(2j)] = s^(2j) * (1*3*...*(2j-1))/(n*(n+2)*...*(n+2j-2)).
    assert first_shell(n)==2*sign_pairs
    poly=[1]
    for a in range(s//2+1):
        poly=[b-a*a*c for b,c in zip([0]+poly,poly+[0])]
    avg=sum(c*s**(2*j)*prod(Q(2*k+1,n+2*k) for k in range(j)) for j,c in enumerate(poly))
    endpoint=prod(s*s-a*a for a in range(s//2+1))
    assert avg*sign_pairs==endpoint
    assert all(p(a*a,s)==0 for a in [*range(0,s//2+1),s])
    assert sum(levels.values())== (300 if n==24 else n*n)
    total=sign_pairs+sum(levels.values())+sum(twisted.values())
    fixed=sum(count*p(2*s*h,s) for d in [levels,twisted] for h,count in d.items())
    print("Rank",n,"antipodal pairs",sign_pairs,"sector dimension",total)
    print("  lower polynomial sum",endpoint,"constant background",fixed)
    print("  highest oscillator multiplicity",levels[s//2])
    if n==48:
        projected=fixed-Q(47,2)*(p(12,6)+p(24,6))
        assert projected==342625614336
        print("  projected background",projected)
    assert levels[s//2]==1 and max(twisted)<s//2
    return total

if __name__=='__main__':
    assert check(24,4,98280,{0:276,1:23,2:1},{Q(1,16):23*4096,Q(9,16):4096})==196884
    assert check(48,6,26208000,{0:47**2,1:47,2:47,3:1},{Q(1,16):2**24})==42987520
