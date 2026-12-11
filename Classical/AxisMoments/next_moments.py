# SPDX-License-Identifier: Apache-2.0
"""Exact projection onto symmetric primary diagrams with at most one loop per component."""
from higher_graphs import (evaluate, close, calibrate, adjacency, canon, n,b,trace, Q,
                           factorial, norm_sq, lru_cache, cycle, permutations, Counter)
from independent_hexagon import on_axis, projection
from molien import mean,sym
from itertools import product
from functools import reduce
from operator import mul
import sys

def partitions(k,count,least=1):
    if count==0:
        if not k:yield ()
        return
    for t in range(least,k//count+1):
        for seq in partitions(k-t,count-1,t):
            yield (t,)+seq


@lru_cache(None)
def rooted(k):
    if k==1:return ('x',)
    answers=set()
    for i in range(1,k):
        for s,t in product(rooted(i),rooted(k-i)):
            answers.add('('+''.join(sorted([s,t]))+')')
    return tuple(sorted(answers))


@lru_cache(None)
def connected(k):
    # At a tree centroid there are three strictly smaller branches,
    # or an edge cutting the tree into equal halves.
    ans=set()
    if k%2==0:
        for r,s in product(rooted(k//2),repeat=2):
            if r<=s:ans.add('E'+r+s)
    for ns in partitions(k,3):
        if 2*max(ns)>=k:continue
        for w in product(*map(rooted,ns)):
            ans.add('T'+''.join(sorted(w)))
    def arrange(s,w):
        if s==0:
            if len(w)<6:return
            ans.add("R"+min(''.join(q[j:]+q[:j]) for q in (w,w[::-1]) for j in range(len(w))))
        for i in range(1,s+1):
            for t in rooted(i):arrange(s-i,w+[t])
    arrange(k,[])
    return tuple(sorted(ans))


def diagrams(k):
    ans=set()
    for cnt in range(1,k//2+1):
        for ns in partitions(k,cnt,2):
            for words in product(*map(connected,ns)):
                ans.add(' '.join(sorted(words)))
    def key(w):return (w.count("R"), len(w)-w.count(' '),w)
    yield from sorted(ans,key=key)


additional={}

@lru_cache(None)
def parse(word):
    if word in additional:return additional[word]
    edges=[]
    scalar=Q(1)
    slots=0
    size=0
    def branch():
        nonlocal pos,slots,size
        token=part[pos]
        pos+=1
        if token=='x':
            slots+=1
            return -slots
        assert token=='('
        node=size
        size+=1
        for _ in range(2):edges.append((node,branch()))
        assert part[pos]==')'
        pos+=1
        return node
    for part in word.split():
        start=slots
        pos=1
        roots=[]
        while pos<len(part):roots.append(branch())
        if part[0]=='R':
            nodes=list(range(size,size+len(roots)))
            size+=len(roots)
            edges.extend(cycle(nodes))
            edges.extend(zip(nodes,roots))
            scalar*=trace(len(roots))*b**(slots-start-len(roots))
        else:
            if part[0]=='T':
                assert len(roots)==3
                edges.extend((size,i) for i in roots)
                size+=1
            else:
                assert part[0]=='E' and len(roots)==2
                edges.append(tuple(roots))
            scalar*=n*b**(slots-start-2)
    assert len(edges)*2==3*size+slots==3*size+word.count('x')
    return edges,size,scalar


@lru_cache(None)
def symmetries(word):
    graph,size,_=parse(word)
    k=word.count("x")
    index=lambda w:w if w>=0 else size-1-w
    adj=adjacency([(index(i),index(j)) for i,j in graph])
    answer=[]
    # Resolve by component so that genuinely univalent vertices remain distinct
    # from cubic ones even on a disconnected graph.
    _,maps=canon(adj)
    base=maps[0]
    for u in maps:
        answer.append(tuple(base.index(u[j+size])-size for j in range(k)))
    return tuple(answer)


@lru_cache(1)
def perms(k):
    return tuple(bytes(v) for v in permutations(range(k)))


@lru_cache(16)
def right_orbits(k,H):
    # one representative under H acting on the values 0,...,k-1.
    left=set(perms(k))
    trans=[bytes(q)+bytes(range(k,256)) for q in H]
    rep={}
    while left:
        s=left.pop()
        for table in trans:
            t=s.translate(table)
            left.discard(t)
            rep[t]=s
    return rep


def matchings(left,right):
    H=symmetries(left)
    J=symmetries(right)
    k=left.count('x')
    g,u,_=parse(left)
    h,v,_=parse(right)
    perm=right_orbits(k,H)
    pending=set(perm.values())
    offset=u+v
    def index(i):return i if i>=0 else offset-i-1
    first=[(index(x),index(y)) for x,y in g]
    while pending:
        p=pending.pop()
        for j in J:
            pending.discard(perm[bytes(p[i] for i in j)])
        idx=lambda i:i+u if i>=0 else offset+p[-i-1]
        value=close(first+[(idx(x),idx(y)) for x,y in h])
        stabilizer=sum(1 for j in J if perm[bytes(p[i] for i in j)]==p)
        count,rem=divmod(len(J)*len(H),stabilizer)
        assert rem==0
        yield p,count,value


def average(left,right):
    if len(symmetries(right))>len(symmetries(left)):left,right=right,left
    k=left.count("x")
    total=sum(v*c for p,c,v in matchings(left,right))
    return Q(total,factorial(k)*3**((parse(left)[1]+parse(right)[1])//2))


def run(k):
    dim=mean(sym[k])
    print('degree',k,'target dimension',dim)
    G=[];v=[];words=[]
    for j,w in enumerate(diagrams(k)):
        if len(words)==dim:break
        row=[average(z,w) for z in words]
        selfdot=average(w,w)
        if G:
            coeffs,dep=projection(G,row,selfdot)
            assert dep>=0
            if not dep:
                assert parse(w)[2]==sum(x*y for x,y in zip(coeffs,v))
                print('dependent',w)
                continue
        for a,y in zip(G,row):a.append(y)
        G.append(row+[selfdot]);words.append(w);v.append(parse(w)[2])
        c,r=projection(G,v,norm_sq(k))
        print(len(words),w,'residual fraction',float(r/norm_sq(k)))
        assert r>=0
        if not r:break
    if not r:
        for w,t in zip(words,c):
            print(w,t)
    print("Final residual",r)
    if k<=7:assert r==0
    if k==8:assert r>0


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for size in [14,16]:
        print('Closed evaluation',size,calibrate(size))
    for k in [int(i) for i in sys.argv[1:]] or [7,8]:
        run(k)
