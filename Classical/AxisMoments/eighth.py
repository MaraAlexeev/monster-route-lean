# SPDX-License-Identifier: Apache-2.0
"""Exact rational coefficients of the eighth moment without a 20-vertex norm."""
from extended import *
from next_moments import additional
from independent_hexagon import spectrum
from calibrate18 import calibrate18
from check_axes import solve

def theta_at_axis():
    # Label 0 is the radial line, 1,2,3 label the 0,1/2,1/16 sectors.
    eig=(b,Q(-1,24),Q(11,24),Q(1,48))
    A=Q(13858,3)
    known={(0,0,0):b*b/n}
    for j in range(1,4):
        known[0,j,j]=spectrum[eig[j]]*eig[j]**2/n
    other=[(1,1,1),(1,2,2),(1,3,3),(2,3,3)]
    def total(indices,test):
        return sum(test(*u) for u in set(permutations(indices)))
    def power(i,j,k):
        return lambda a,c,d:eig[a]**i*eig[c]**j*eig[d]**k
    tests=[lambda a,c,d,i=i:int(a==i) for i in range(1,4)]+[power(1,1,0)]
    rhs=[spectrum[eig[i]]*A for i in range(1,4)]+[899*A*n]
    G=[[total(q,test) for q in other] for test in tests]
    r=[y-sum(v*total(q,test) for q,v in known.items()) for y,test in zip(rhs,tests)]
    known.update(zip(other,solve(G,r)))
    value=sum(v*total(q,power(2,3,3)) for q,v in known.items())
    assert value==Q(54727763902273,13759414272)
    return value

def main():
    for size in (14,16):print(calibrate(size))
    print(calibrate18())
    key='xxxxxxxx233'
    additional[key]=(theta((2,3,3)),10,theta_at_axis())
    words=[]
    G=[]
    for w in diagrams(8):
        row=[average(z,w) for z in words]
        selfdot=average(w,w)
        if G and projection(G,row,selfdot)[1]==0:continue
        for a,y in zip(G,row):a.append(y)
        G.append(row+[selfdot])
        words.append(w)
        if len(words)==15:break
    assert len(words)==mean(sym[8])-1
    values=[parse(w)[2] for w in words]
    c,loss=projection(G,values,norm_sq(8))
    assert loss==Q(9486806466769325,391872409178865788995226656232777449472)
    mixed=[average(w,key) for w in words]
    d,_=projection(G,mixed,Q(0))
    k=theta_at_axis()-sum(i*j for i,j in zip(c,mixed))
    print("Squared residual",loss,"pairing with theta",k)
    assert k and k==theta_at_axis()-sum(i*j for i,j in zip(d,values))
    alpha=loss/k
    coefficients=[i-alpha*j for i,j in zip(c,d)]+[alpha]
    assert sum(i*j for i,j in zip(coefficients,values+[theta_at_axis()]))==norm_sq(8)
    for w,v in zip(words+["Theta(2,3,3)"],coefficients):print(w,v)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    main()
