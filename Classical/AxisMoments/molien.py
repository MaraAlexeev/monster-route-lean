# SPDX-License-Identifier: Apache-2.0
"""Use GAP CTblLib 1.3.11 data/ctomonst.tbl (in cwd), never execute GAP data."""
from pathlib import Path
import hashlib, re
from fractions import Fraction as Q
from math import comb

def read():
    f=Path('ctomonst.tbl').read_bytes()
    assert hashlib.sha256(f).hexdigest()=='e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f'
    s=''.join(f.decode('latin1').split())
    def ints(z):
        return list(map(int,z.split(',')))
    def centralizer(g):
        return ints(s.split('MOT("'+g+'",',1)[1].split('],[',1)[1].split('],',1)[0])
    z=centralizer('M')
    h=centralizer('2.B')
    fusion=[j-1 for j in ints(s.split('ALF("2.B","M",[',1)[1].split(']',1)[0])]
    tbl=s.split('MOT("M",',1)[1]
    primes=tbl.split('],[,',1)[1].split(']],[[',1)[0]+']'
    power={1:list(range(194))}
    for a in re.finditer(r'\[([0-9,]+)\]',primes):
        idx=2+re.sub(r'\[[0-9,]+\]','',primes[:a.start()]).count(',')
        power[idx]=[j-1 for j in ints(a.group(1))]
    for k in range(2,17):
        if k not in power:
            d=next(t for t in range(2,k) if k%t==0)
            power[k]=[power[d][i] for i in power[k//d]]
    p=ints('196883,'+tbl.split('[196883,',1)[1].split(']',1)[0])
    assert len(p)==len(z)==194 and len(h)==len(fusion)
    assert sum(Q(1,c) for c in z)==sum(Q(1,c) for c in h)==1
    return p,z,power,fusion,h

p,z,power,fusion,h=read()
def mean(v):
    u=sum(Q(i,c) for i,c in zip(v,z))
    assert u.denominator==1
    return int(u)
def baby(v):
    u=sum(Q(v[j],c) for j,c in zip(fusion,h))
    assert u.denominator==1
    return int(u)
def prod(a,b):return [x*y for x,y in zip(a,b)]
sym=[[1]*194]
for k in range(1,17):
    vals=[sum(p[power[i][j]]*sym[k-i][j] for i in range(1,k+1)) for j in range(194)]
    assert all(w%k==0 for w in vals)
    sym.append([w//k for w in vals])
    assert sym[-1][0]==comb(196883+k-1,k)

if __name__=='__main__':
    print('k  inv(Sym^k)  fixed-by-2.B(Sym^k)  inv(P^tensor k)  norm(Sym^k)')
    for k,x in enumerate(sym):
        print(k,mean(x),baby(x),mean([i**k for i in p]),mean(prod(x,x)))
