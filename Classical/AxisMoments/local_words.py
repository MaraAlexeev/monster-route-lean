# SPDX-License-Identifier: Apache-2.0
"""Which ten-leaf cycle words remain after mixed lower-degree identities?
Use python3 -B local_words.py with the same files as next_moments.py.
"""
from itertools import combinations
from math import factorial, gcd
from collections import Counter
from functools import reduce
from next_moments import calibrate, diagrams, symmetries, matchings


def canon(word):
    return min(u[i:]+u[:i] for u in (word,word[::-1]) for i in range(len(u)))


def lift(word,mask):
    if not word.startswith('R') or ' ' in word:return None
    token=word[1:].replace('(xx)','d')
    pos=0
    result=''
    for v in token:
        if v=='x':
            result+='d' if pos in mask else 'x'
            pos+=1
        elif v=='d':
            if pos in mask or pos+1 in mask:return None
            result+='d'
            pos+=2
        else:return None
    assert result.count('x')+2*result.count('d')==10
    return canon(result)


ALL=sorted({lift(w,()) for w in diagrams(10) if lift(w,())},key=lambda s:(len(s),s))


def eliminate(rows):
    pivots={}
    for row in rows:
        v=list(row)
        for j in range(len(v)):
            if not v[j]:continue
            if j not in pivots:
                pivots[j]=v
                break
            p=pivots[j]
            v=[x*p[j]-y*v[j] for x,y in zip(v,p)]
            g=reduce(gcd,v)
            if g>1:v=[z//g for z in v]
        else:assert not any(v)
    return pivots


def mixed(k):
    a=10-k
    masks=list(combinations(range(k),a))
    words=sorted(diagrams(k),key=lambda w:-len(symmetries(w)))
    rows,rep=[],{}
    for w in words:
        ids={}
        for s in masks:
            if s in ids:continue
            orb={tuple(sorted(p[i] for i in s)) for p in symmetries(w)}
            for t in orb:ids[t]=len(rows)
            rows.append((w,s,len(orb),lift(w,s)))
        rep[w]=ids
    n=len(rows)
    G=[[0]*(n+len(ALL)) for _ in range(n)]
    for i,(w,s,m,t) in enumerate(rows):
        if t:G[i][n+ALL.index(t)]=m
    for index,w in enumerate(words):
        for v in words[index:]:
            mass=0
            for p,c,value in matchings(w,v):
                mass+=c
                for s in masks:
                    i,j=rep[w][tuple(sorted(p[l] for l in s))],rep[v][s]
                    G[i][j]+=c*value
            assert mass==factorial(k)
            if w!=v:
                for i in set(rep[w].values()):
                    for j in set(rep[v].values()):
                        G[j][i]=G[i][j]
    assert all(G[i][j]==G[j][i] for i in range(n) for j in range(n))
    pivots=eliminate(G)
    relations=[v[n:] for j,v in pivots.items() if j>=n]
    assert (n,len(pivots)-len(relations),len(pivots)) == {
        7:(55,40,45), 8:(125,82,88)
    }[k]
    print('Degree',k,'mixed diagrams',n,'Gram rank',len(pivots)-len(relations),
          'rank of images for this degree alone',len(relations))
    return relations


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for size in (14,16):calibrate(size)
    assert len(ALL)==13
    print('Cycle words, d is a cherry',ALL)
    relations=[]
    for k in (7,8):
        relations.extend(mixed(k))
    pivots=eliminate(relations)
    for j,v in sorted(pivots.items()):
        print('relation',[(t,i) for t,i in zip(ALL,v) if i])
    remaining=[v for j,v in enumerate(ALL) if j not in pivots]
    assert remaining==['ddxxdxx','dxdxdxx','dxdxxxxx','dxxdxxxx','dxxxdxxx',
                       'dxxxxxxxx','xxxxxxxxxx']
    print('Remaining',remaining)
