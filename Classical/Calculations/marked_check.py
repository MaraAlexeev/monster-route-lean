# SPDX-License-Identifier: Apache-2.0
"""Exact local checks for MarkedCheck.md. Uses only Python's standard library."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, permutations

mu = F(3,7)
g = F(7,5)

# Transverse spectral labels are z/B, a=B^2. Each column is one unordered triple.
def system(a, data):
    D = 4+15*a
    c = F(196,5*D)
    def energy(z):
        return (18*a*z*z + 3*a*z + F(8,5))/D
    assert all(0 <= energy(z) <= g and -1 <= z <= F(1,2) for z in data)
    moments = [1 + sum(n*z**j for z,n in data.items()) for j in range(6)]
    assert moments[:5] == [1938,0,F(260,3*a),-F(44,3*a),(F(52,9)+F(44,3)*a)/a**2]
    target = -F(5,81*a*a)*(81*a+32)
    print("B²",a,"fifth trace / B⁵",moments[5],"required",target)
    cols = [k for k in multisets(sorted(data),3) if k[0] != F(1,2)]
    M = []
    for z,n in data.items():
        m = energy(z)
        p = 1+a*z*(1-z)
        rhs = [F(260,3)-2*a*z*z, -F(44,3)*z-a*z*z-a*z**3,
               (5*m+2*c)/mu-m-a*z*z*(g+m),
               (2/mu**2-2*p**2)/a,
               2*m*(2-m)/mu-2*m*m-2*a*z*z*(g-m)**2,
               -2*(g-m)*z/mu-2*(g-m)*z*p]
        rows = [[F(0) for k in cols]+[n*r] for r in rhs]
        for j,k in enumerate(cols):
            for x,s,t in set(permutations(k)):
                if x!=z: continue
                d = energy(s)-energy(t)
                for row,v in zip(rows,[1,s,energy(s),(s-t)**2,d*d,d*(s-t)]):
                    row[j]+=v
        M.extend(rows)
    return cols,M

def solve(rows,seed=None,verbose=True):
    M = [r[:] for r in rows]
    l = len(M[0])-1
    pivots = []
    for j in range(l):
        i = len(pivots)
        k = next((k for k in range(i,len(M)) if M[k][j]), None)
        if k is None: continue
        M[i],M[k] = M[k],M[i]
        v = M[i][j]
        M[i] = [b/v for b in M[i]]
        for k,r in enumerate(M):
            if k!=i and r[j]:
                M[k] = [u-r[j]*v for u,v in zip(r,M[i])]
        pivots.append(j)
    if any(r[-1] for r in M[len(pivots):]):
        return None
    x = [F(0)]*l if seed is None else [F(k,10**5) for k in seed]
    assert len(x)==l
    for i,j in enumerate(pivots):
        x[j] = M[i][-1]-sum(v*x[k] for k,v in enumerate(M[i][:-1]) if k!=j)
    assert all(sum(a*b for a,b in zip(r,x))==r[-1] for r in rows)
    if verbose: print("rank",len(pivots),"columns",l,"minimum",min(x))
    return x

A,B,C = F(-2,3),F(-1,12),F(1,9)
cols,M = system(3,{A:22,B:1024,C:891})
x = solve(M)
assert {k:v for k,v in zip(cols,x) if v}=={(A,C,C):1848,(B,B,C):44352,(C,C,C):29106}
def data(nums,counts):
    return {F(k,6):n for k,n in zip(nums,counts)}
cols,M = system(1,data([-5,-2,-1,0,1,2],[34,13,866,98,796,130]))
assert solve(M) is None
cols,M = system(1,data([-4,-2,-1,0,1,2,3],[71,88,386,687,620,35,50]))
# Free coordinates from a numerical feasibility search. Pivot entries are ignored.
seed = [178313,94669,82382,40933,3927663,4853608,2485860,103641,44587,11050,37769,
        3526356,642028,15885,2269,10458704,7709982,33575904,62287930,80024821,14444183,
        10981164,178986169,3028020,7732989,3297,6331,24443,49345,49905,36404,14398,
        2759,30136726,5255,2640,105878489,6737,3996143,21244507,225051235,12947,
        14876,4907,18678,21564,14545,32411,15195,6939,109490000,341996500,646,79861746,
        709507704,574143590,19269582,25085,20732425,19593230,2195,622524,4208,20255,
        301871466,579616683,118217905,65687225,577421150,2016662,4420,931,2178,1803,
        540148688,29726447,115980064,7258,101206,2248234,5570,11909,8882269]
x = solve(M,seed)
assert min(x)>0
avg = sum(2*v/(1-2*k[0]) for k,v in zip(cols,x) if k[1]==F(1,2))/(50*52)
print("fourth variation lower test",avg)
assert avg<F(1,4)

# Check the elimination without a symbolic dependency. After multiplying by D²
# the row polynomial has total degree <=7 in (B,z). Interpolate in z first,
# then compare the contracted polynomials in B at eight distinct arguments.
for b in range(8):
    D = 4+15*b*b
    c = F(196,5*D)
    samples = []
    for z in range(8):
        h = (18*z*z+3*b*z+F(8,5))/D
        p = 1+z*(b-z)
        M = -F(44,3)*z-b*z*z-z**3
        H = (5*h+2*c)/mu-h-z*z*(g+h)
        J = 2*h*(2-h)/mu-2*h*h-2*z*z*(g-h)**2
        K = -2*(g-h)*z/mu-2*(g-h)*z*p
        samples.append([F(z**j) for j in range(8)]+[D**2*((z*J-h*K)/2-h*h*M+h*z*H)])
    poly = solve(samples,verbose=False)
    assert poly[5:]==[F(224*81,3),0,0]
    moments = [1938,0,F(260,3),-F(44,3)*b,F(52,9)+F(44,3)*b*b,0,0,0]
    assert sum(v*(moments[j]-b**j) for j,v in enumerate(poly))==F(224,3)*(405*b**3+160*b)
print("fifth trace elimination passed")
