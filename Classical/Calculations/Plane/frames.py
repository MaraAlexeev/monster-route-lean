# SPDX-License-Identifier: Apache-2.0
"""Finite generation on the binary labels, using only the plane and NumPy."""
import numpy as np
import fromflag as f

if not __debug__:
    raise RuntimeError("Enable assertions")

def binary_sign(e, v):
    a,b=v&f.m,v>>12
    p=(b&f.omega).bit_count()%2
    nu=((b&e).bit_count()+(f.theta[e]&a).bit_count()+p*(f.code[e].bit_count()//4))%2
    c=f.dual(f.code[e]&f.code[a])
    return (a^(p*e)^(nu*f.omega))|((b^c^(p*f.theta[e]))<<12)

def lookup(rows):
    table=np.zeros((3,256),dtype=np.uint32)
    for i,v in enumerate(rows):
        a=table[i//8]
        k=1<<(i%8)
        a[k:2*k]=a[:k]^v
    return table

def apply(T,x):
    return T[0][x&255]^T[1][(x>>8)&255]^T[2][x>>16]

def orbit(gens):
    seen=np.zeros(1<<24,dtype=bool)
    seen[f.omega]=True
    frontier=np.array([f.omega],dtype=np.uint32)
    while len(frontier):
        new=[]
        for g in gens:
            z=apply(g,frontier)
            fresh=z[~seen[z]]
            seen[fresh]=True
            new.append(fresh)
        frontier=np.concatenate(new)
    return int(seen.sum())

def frame_orbit():
    shift=lookup([f.singer(1<<i)%f.Z for i in range(24)])
    signs=[]
    short=np.array([x[0] for x in f.short])
    vectors=np.stack([f.decode(x) for x in short])
    for e in (1<<i for i in range(12)):
        table=lookup([binary_sign(e,1<<i) for i in range(24)])
        signs.append(table)
        dest=apply(table,short)
        y=vectors[[f.index[d] for d in dest]]
        z=vectors*np.array([1-2*((f.code[e]>>j)&1) for j in range(24)])
        assert ((y==z).all(axis=1)|(y==-z).all(axis=1)).all()
    count=orbit([shift]+signs)
    print('Frames',count,flush=True)
    assert count==2**23+2**11-1-98280==8292375

ident=tuple(range(24))
def mul(p,q):
    return tuple(q[i] for i in p)
def inv(p):
    return tuple(p.index(i) for i in ident)
def sgs(gens):
    # Schreier stabilizers along the ordered coordinate base.
    order=1
    sizes=[]
    for k in ident:
        d={k:ident}
        todo=[k]
        while todo:
            i=todo.pop()
            for g in gens:
                j=g[i]
                if j not in d:
                    d[j]=mul(d[i],g)
                    todo.append(j)
        if len(d)==1:continue
        order*=len(d)
        sizes.append(len(d))
        invd={i:inv(g) for i,g in d.items()}
        gens={mul(mul(p,g),invd[g[i]]) for i,p in d.items() for g in gens}-{ident}
    return order,sizes

def coordinate_group():
    R=f.lattice()
    gens=set()
    # Products R^i D_e R^(-i) that preserve the original frame.
    for i,e in [(7,35),(6,449),(8,48),(9,265)]:
        T=np.linalg.matrix_power(R,i)
        w=4**i
        assert np.all(T%(w//4)==0)
        T=T//(w//4)
        signs=[1-2*((f.code[e]>>j)&1) for j in range(24)]
        p=np.abs((T*signs)@T.T)
        assert (p.sum(axis=0)==16).all() and (p.max(axis=1)==16).all()
        gens.add(tuple(int(k) for k in p.argmax(axis=1)))
    order,sizes=sgs(gens)
    print('Permutation quotient',order,'successive orbit lengths',sizes,flush=True)
    assert order==244823040

if __name__=='__main__':
    frame_orbit()
    coordinate_group()
