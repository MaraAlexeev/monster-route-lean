# SPDX-License-Identifier: Apache-2.0
"""A modular Gram certificate for all 146 invariant (4,4) operators."""
from ordered_six import *
from next_moments import additional
from calibrate18 import calibrate18
from math import isqrt

# In each pair the sum is (2,3,3). Cut the three paths of the theta
# diagram between the indicated initial and final runs of leaves.
pairs=[((1,1,2),(1,2,1)), ((0,2,2),(2,1,1)), ((1,0,3),(1,3,0))]
word='xxxxxxxx233'

def mixed_gram():
    # The Gram for the short words and their inner products with the
    # three new columns. Entries use the scaled cubic sqrt(3) f.
    words=sorted(diagrams(8),key=lambda w:-len(symmetries(w)))
    additional[word]=(theta((2,3,3)),10,None)
    masks,reps,cuts=colored(words+[word])
    count=len(cuts)-len(set(reps[word].values()))
    assert count==237
    G=[[0]*count for _ in range(count)]
    V=[[0]*count for _ in pairs]
    which={}
    for j,(a,b) in enumerate(pairs):
        assert tuple(x+y for x,y in zip(a,b))==(2,3,3)
        subset=tuple(i+o for k,o in zip(a,(0,2,5)) for i in range(k))
        which[reps[word][subset]]=j
    assert len(which)==3
    # Normalize each extra column as a single coloring. Its inner
    # product uses all (4!)² matchings of its two color classes.
    sizes=Counter(reps[word].values())
    for j,w in enumerate(words):
        for z in words[j:]+[word]:
            marked=[s for s in masks if z!=word or reps[z][s] in which]
            mass=0
            for p,c,v in matchings(w,z):
                mass+=c
                for subset in marked:
                    image=tuple(sorted(p[i] for i in subset))
                    r,s=reps[w][image],reps[z][subset]
                    if z==word:
                        V[which[s]][r]+=c*v
                    else:
                        G[r][s]+=c*v
                        if z!=w:G[s][r]+=c*v
            assert mass==factorial(8)
        print("matched",j+1,"of",len(words),w,flush=True)
    for s,j in which.items():
        assert all(v%sizes[s]==0 for v in V[j])
        V[j]=[v//sizes[s] for v in V[j]]
    assert eliminate(G)==143
    return G,V

def theta_gram():
    # To compare (a,b) against (c,d), glue the four leaves of a to c
    # and b to d independently. Each of the resulting tensors has six
    # open ends. Evaluate their inner product in a complete basis.
    graphs,M=six_basis()
    G=[[0]*3 for _ in range(3)]
    for j,(a,b) in enumerate(pairs):
        for k,(c,d) in enumerate(pairs[:j+1]):
            x=projection_vector(a,c,graphs)
            y=projection_vector(b,d,graphs)
            G[j][k]=G[k][j]=weighted(x,M,y)
    return G

def main():
    assert all(prime%j for j in range(2,isqrt(prime)+1))
    for i in (14,16):print('calibration',i,calibrate(i))
    for k in range(3,8):ordered(k,3)
    T=theta_gram()
    print('new columns',T)
    print('calibration 18',calibrate18())
    G,V=mixed_gram()
    ids,I=inverse(G)
    assert len(ids)==143
    V=[[v[i] for i in ids] for v in V]
    R=[[(t-weighted(v,I,u))%prime for t,v in zip(row,V)]
       for row,u in zip(T,V)]
    print('residual Gram',R)
    assert R==[[196345,461472,457746],[461472,569075,760732],
              [457746,760732,618112]]
    (a,b,c),(_,d,e),(_,_,f)=R
    det=(a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d))%prime
    print('determinant modulo',prime,det)
    assert det==37907
    dim=mean(prod(sym[4],sym[4]))
    assert len(ids)+eliminate(R)==dim==146
    print('Fourth symmetric power endomorphisms',dim)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    main()
