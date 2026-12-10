"""Recover the multiplier of a possible five-point difference by sphere residues."""
from functools import lru_cache
from itertools import product
from math import factorial,prod
from fractions import Fraction as F
cache=lru_cache(None)
# Full Casimirs after (2.9) in Matsuo. Digits are negative Virasoro modes.
K={0:{'':196884},2:{'2':32814},4:{'4':8319,'22':2542},
   6:{'6':3492,'42':1302,'33':F(1271,2),'222':124},
   8:{'8':F(3863,2),'62':552,'53':434,'44':F(333,2),'422':96,'332':93,'2222':F(13,3)},
   10:{'A':1182,'82':F(613,2),'73':207,'64':141,'622':41,'55':74,'532':64,
       '442':F(99,4),'433':24,'4222':F(9,2),'3322':F(13,2),'22222':F(7,60)}}
# Skew symmetry determines odd coefficients. Mode 1 denotes translation.
for k in range(1,11,2):
    K[k]={}
    for i in range(k):
        for w,c in K[i].items():
            if not w:continue
            s='1'*(k-i)+w
            K[k][s]=K[k].get(s,0)+F((-1)**i*c,2*factorial(k-i))

def comps(n,r):
    if r==0:
        if n==0:yield ()
    elif r==1:
        if n>=0:yield (n,)
    else:
        for a in range(n+1):
            for t in comps(n-a,r-1):yield (a,)+t

@cache
def vand(d):
    # Coefficient in reciprocal Vandermonde in descending radii.
    if len(d)==1:return int(d==(0,))
    return sum(vand(tuple(x-y for x,y in zip(d[1:],t))) for t in comps(1-len(d)-d[0],len(d)-1))

@cache
def ward(w,d):
    if d[0]>-4:return 0
    if not w:return vand(d)
    m=int(w[0],16)
    return sum((m-2-a)*ward(w[1:],d[:i]+(a+m,)+d[i+1:]) for i,a in enumerate(d))

def origin(k):
    return sum(prod((1,-2,1)[j] for j in r)*sum(c*ward(w,tuple(j-4 for j in r)) for w,c in K[k].items())
               for r in product(range(3),repeat=5) if sum(r)==10-k)

def pole(i):
    # At z_i moved to zero, reciprocal Vandermonde has a monomial
    # (-1)^(4-i) / product(z_j, j != i) times the four-point reciprocal.
    return (-1)**(4-i)*sum(prod((1,-2,1)[j] for j in r)*vand(tuple(-1-j for j in r))
                            for r in product(range(3),repeat=4) if sum(r)==2)
if __name__=='__main__':
    a=list(map(origin,range(11)))
    b=list(map(pole,range(5)))
    print('Origin terms:',a)
    print('Finite poles:',b)
    print('Multiplier:',sum(a)-sum(b))
    assert sum(a)-sum(b)==26
    # Independent pentagon example in the known Leech inversion extension.
    from itertools import permutations
    signs=lambda p:(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    alt=sum(F(signs(p),prod((p[i]-p[i-1])**2 for i in range(5))) for p in permutations(range(5)))/120
    A=alt*prod(i-j for i in range(5) for j in range(i+1,5))
    shuffle=sum(signs(sorted(range(5),key=lambda i:t[i])) for t in product(range(2),repeat=5))
    trace=F(10,120)*(24+F(shuffle,2)+F(4096,32))
    assert A==F(1,2) and shuffle==8 and trace==13==26*A
    print("Pentagon example: alternating form =",A,"and alternating trace =",trace)
