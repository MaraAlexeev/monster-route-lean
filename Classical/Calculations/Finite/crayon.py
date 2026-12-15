# SPDX-License-Identifier: Apache-2.0
"""A deterministic orbit certificate for two moves in mmgroup 1.0.8.

Run python3 -B crayon.py. No group-order call or random vector is used.
Use --plane to compare the fixed input words to Norton's named generators.
Use --all to compute all 169 first returns. Requires mmgroup and numpy.
"""
from importlib.metadata import version
from sys import argv
from mmgroup import MM0, MMV

# Explicit mmgroup atoms. Subscripts with suffix h in printed words are hex.
SEED = [('y',0x52), ('x',0x1801), ('d',0x70f), ('p',154721763),
        ('l',2), ('p',1460160), ('l',2)]
U = MM0(SEED)
X = MM0('t',1)
V = MMV(3)
start = V('A',1,0)
SAMPLES = [(0,0,13), (0,1,119), (0,2,66), (0,5,95), (0,8,94),
           (0,10,41), (2,3,29), (2,4,92), (4,12,59), (6,11,71),
           (12,10,62)]
OGG = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)

def power(k):
    return [U]*(k%13)

def cycle(moves, bound):
    y=start
    for n in range(1,bound+1):
        for g in moves:
            y=y*g
        if y==start:
            return n
    raise ValueError("No return in stated range")

def W(i,j):
    return [U,X]+power(i)+[X]+power(j)+[X]

def primes(numbers):
    return tuple(p for p in range(2, max(numbers)+1)
                 if all(p%q for q in range(2,p)) and any(n%p==0 for n in numbers))

def main():
    print('mmgroup',version('mmgroup'))
    assert version('mmgroup')=='1.0.8'
    assert start*X == V('B',1,0)-V('C',1,0)
    for name,moves,n in [('X',[X],3),('U',[U],13),
                         ('U X U^2 X U^3 X^-1',[U,X,U,U,X,U,U,U,X,X],59)]:
        assert cycle(moves,n)==n
        first=start
        for g in moves:
            first=first*g
        print(name,'period',n,'first support',len(first.as_sparse()),flush=True)
    periods=[]
    for i,j,n in SAMPLES:
        m=cycle(W(i,j),n)
        print(i,j,m,flush=True)
        assert m==n
        periods.append(m)
    assert primes(periods)==OGG
    print('Primes',primes(periods),flush=True)
    if '--plane' in argv:
        from mmgroup import MM
        from mmgroup.bimm import Norton_generators, P3_BiMM
        _,_,u,_,x=Norton_generators(check=True)
        assert MM(SEED)==u and MM('t',1)==x==P3_BiMM(['P0','L0']).decompose()[0]
        assert u.chi_G_x0()[0]==-2
        print("Norton generator check passed")
    if '--all' in argv:
        table=[]
        for i in range(13):
            line=[cycle(W(i,j),119) for j in range(13)]
            print(' '.join(f'{n:3d}' for n in line),flush=True)
            table.extend(line)
        assert primes(table)==OGG
        print("All 169 periods checked")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    main()
