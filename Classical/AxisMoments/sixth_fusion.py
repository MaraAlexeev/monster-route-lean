# SPDX-License-Identifier: Apache-2.0
"""Direct contraction test of the cubic axis equation in the degree-six functional."""
from sixth_from_ranks import *
from collections import Counter
from functools import lru_cache
from higher_graphs import canon,adjacency,edges

w2=Q(1,d)*n
w3=w2*b/A
coeffs={2:[w2],3:[w3],4:m4,5:m5,6:m6}
models={2:[[(-1,-2)]],3:[ih.tree((1,2,3))],
        4:[[(-1,-2),(-3,-4)],ih.tree((1,2),(3,4))],5:ih.quintic,6:ih.sextic}

@lru_cache(None)
def tensor(c):
    leaves=[i for i,row in enumerate(c) if len(row)==1]
    k=len(leaves)
    assert k in range(2,7)
    return sum(coef*sum(close(edges(c)+attach(g,p)) for p in permutations(leaves))
               for coef,g in zip(coeffs[k],models[k]))/factorial(k)

def evaluate_terms(paths,theta):
    # If theta, two full cubics with three paths between, carrying the
    # displayed numbers of full D_y insertions. Otherwise a single trace.
    k=sum(paths)
    if k==0 and not theta:
        return d+1
    if k==1:
        return 0
    inner=[]
    external=[]
    j=2
    for length in paths:
        path=list(range(j,j+length))
        if theta:
            inner.extend(zip([0]+path,path+[1]))
        else:
            inner.extend(cycle(path))
        external.extend((v,1-v) for v in path)
        j+=length
    total=0
    for mask in product(range(2),repeat=len(inner)):
        deleted=Counter(v for flag,edge in zip(mask,inner) if flag for v in edge)
        if 2 in deleted.values():continue
        scale,g=fold(external+[e for e,t in zip(inner,mask) if not t])
        if not scale:continue
        if not k:
            total+=scale*close(g)
        else:
            f=tuple((x+k,y+k) for x,y in g)
            total+=scale*tensor(canon(adjacency(f))[0])
    return total

def mul(p,q):
    r=Counter()
    for u,z in p.items():
        for v,t in q.items():
            r[tuple(i+j for i,j in zip(u,v))]+=z*t
    return r

def add(*parts):
    z=Counter()
    for t,p in parts:
        for u,v in p.items():
            z[u]+=t*v
    return z

def W(a,b,c):
    s=add((1,a),(1,b),(1,c))
    p=add((1,mul(a,b)),(1,mul(a,c)),(1,mul(b,c)))
    return add((1,mul(add((17,s),(-212,one)),add((1,mul(s,s)),(-4,p)))),
               (168,mul(mul(a,b),c)))

one={(0,0,0):1}
def axis(i):return {(0,0,0):Q(2,3),tuple(int(i==j) for j in range(3)):Q(16,3)}

def check_fusion():
    a,b0,c=map(axis,range(3))
    w=W(a,b0,c)
    t=Counter()
    for v,z in mul(w,w).items():
        t[tuple(sorted(v))]+=z
    lhs=sum(z*evaluate_terms(v,True) for v,z in t.items())
    N=mul(a,add((216,one),(1,a)))
    h=W({(0,0,0):32},a,a)
    def eval_tr(p):
        return sum(z*evaluate_terms([i],False) for (i,j,k),z in p.items())
    cross=384*3*Q(3,16)*eval_tr(mul(mul(a,N),h))
    rhs=384**2*Q(3,4)*(3*eval_tr(mul(N,N))+6*(32*248)**2)
    print('squared terms',lhs,cross,rhs, 'residual',lhs-2*cross+rhs)
    assert lhs==cross==rhs==6223445587132416

if __name__=='__main__':
    prepare()
    check_fusion()
