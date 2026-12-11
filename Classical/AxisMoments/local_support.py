# SPDX-License-Identifier: Apache-2.0
"""Audit the CTblLib input and the multiplicity-one obstruction.
Run alongside molien.py and CTblLib 1.3.11 data/ctomonst.tbl.
All group averages below use integer class sizes. No GAP code is run.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, prod
from pathlib import Path


def entries(text):
    """Top-level entries in the first list, keeping empty power map slots."""
    assert text[0]=='['
    start, depth = 1, 0
    for i,ch in enumerate(text[1:],1):
        if depth==0 and ch in ',]':
            yield text[start:i]
            start = i+1
            if ch==']':
                return
        depth += (ch=='[')-(ch==']')
    raise ValueError("Missing closing bracket")


def integers(row):
    return list(map(int,entries(row)))


def table(text,group):
    s=text.split('MOT("'+group+'",',1)[1]
    # The first argument after the name is an information string list.
    return list(entries('['+s.split('],',1)[1].split(');',1)[0]+']'))


data=''.join(Path('ctomonst.tbl').read_text(encoding='latin1').split())
centralizers,maps,irreps,*_=table(data,'M')
center=integers(centralizers)
counts=[center[0]//c for c in center]
assert sum(counts)==center[0] and len(counts)==194
assert all(c*n==center[0] for c,n in zip(center,counts))
hcenter=integers(table(data,'2.B')[0])
hcounts=[hcenter[0]//c for c in hcenter]
fusion=[i-1 for i in integers(data.split('ALF("2.B","M",')[1])]
assert sum(hcounts)==hcenter[0] and len(fusion)==len(hcenter)
assert all(c*n==hcenter[0] for c,n in zip(hcenter,hcounts))
assert center[0]==hcenter[0]*97239461142009186000

D=196883
F=18538750076
A=1109944460516150
U=47377503606648784400
L=49609712911192813665
endpoints=(L,60683762052057587326065,433528694560598978525184,
           1037605886984697481755304)
chain=(1,D,F,A,U)
dims=chain+endpoints

def row_of_degree(degree):
    row, = [row for row in entries(irreps) if row.startswith('['+str(degree)+',')]
    result=integers(row)
    assert len(result)==len(counts)
    return result


chars={d:row_of_degree(d) for d in dims}
P=chars[D]
powers={i:[x-1 for x in integers(s)] for i,s in enumerate(entries(maps),1) if s}
powers[1]=list(range(len(counts)))
for k in range(2,17):
    if k not in powers:
        d=next(i for i in range(2,k) if k%i==0)
        powers[k]=[powers[k//d][i] for i in powers[d]]
    assert len(powers[k])==len(counts)
    for d in range(1,k+1):
        if k%d==0:
            assert powers[k]==[powers[d][i] for i in powers[k//d]]


def average(*rows):
    assert all(len(row)==len(counts) for row in rows)
    value=sum(prod(factors) for factors in zip(counts,*rows))
    q,r=divmod(value,center[0])
    assert not r
    return q


def fixed(d):
    q,r=divmod(sum(c*chars[d][i] for c,i in zip(hcounts,fusion)),hcenter[0])
    assert not r
    return q


def symmetric(k):
    """Direct S_k average via cycles, independent of Newton recurrence."""
    classes=Counter()
    for perm in permutations(range(k)):
        seen=set()
        lengths=[]
        for i in perm:
            if i in seen:
                continue
            size=0
            while i not in seen:
                seen.add(i)
                i=perm[i]
                size+=1
            lengths.append(size)
        classes[tuple(sorted(lengths))]+=1
    values=[]
    for j in range(len(counts)):
        total=sum(c*prod(P[powers[i][j]] for i in part) for part,c in classes.items())
        q,r=divmod(total,factorial(k))
        assert not r
        values.append(q)
    assert values[0]==comb(D+k-1,k)
    return values


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from molien import p,z,power,sym,h,fusion as original_fusion
    assert (P,center,hcenter,fusion)==(p,z,h,original_fusion)
    assert all(powers[j]==power[j] for j in range(1,17))
    for k in range(8):
        v=symmetric(k)
        assert v==sym[k]
        print("degree",k,"invariants",average(v))
    assert average(sym[7])==6
    assert all(average(chars[d],chars[e])==int(d==e) for d in dims for e in dims)
    for j,d in enumerate(chain[1:],1):
        assert all(average(chars[d],*([P]*k))==(k==j) for k in range(j+1))
        assert average(chars[d],sym[j])==1
        assert average(chars[d],chars[chain[j-1]],P)==1
        assert fixed(d)==1
    assert average(chars[F],P,chars[F])==1
    assert 2*F>comb(D+1,2)
    print("degree, tensor multiplicities 0 through 5, symmetric fifth, U x P, 2.B fixed, 2A ratio")
    for d in endpoints:
        x=chars[d]
        row=[average(x,*([P]*j)) for j in range(6)]
        checks=row+[average(x,sym[5]),average(x,chars[U],P),fixed(d)]
        print(d,*checks,Q(x[1],d))
        assert checks==[0,0,0,0,0,1,1,1,int(d==L)]
    assert len({Q(chars[d][1],d) for d in endpoints})==4
    print("Combined dimension of the four components",sum(endpoints))


if __name__=="__main__":
    main()
