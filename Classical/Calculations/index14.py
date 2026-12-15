# SPDX-License-Identifier: Apache-2.0
"""A formal control for the row equations. Standard library, no solver."""
from threshold_rows import system, solve, Q
from itertools import permutations

def candidate(second=0):
    A,d,T,S=system(14)
    assert S==[-10,-8,-6,-4,-2,2,4,6,8,10,12]
    N=[0,0,31,5,57,233,114,1029,320,30,118]
    J=[76,55,86,90,100,83,87,64,104,56,67,69,80,98,75,79,95,63,58,93,74,65,66,103,59,71,82,107,73,97,91,78,96,52,85,92,61,62,77]
    if second:
        N=[0,0,18,49,23,121,422,735,424,35,110]
        J=[55,91,104,90,98,68,93,66,76,107,59,64,65,87,75,58,73,71,54,77,97,96,78,106,103,86,85,62,99,80,83,100,82,63,52,84,92,79,69]
    extra=[]
    if second==2:
        N=[0,0,26,24,37,219,184,945,360,25,117]
        J=[87,68,86,63,59,58,102,76,96,62,64,74,73,70,103,82,55,81,78,107,90,85,101,77,93,98,69,95,92,54,100,91,106,65,79,66,83,80,94,75]
        extra=[[0]*39+[1,Q(300)]]
    v=solve(extra+[[a[i] for i in J]+[b-sum(x*y for x,y in zip(a[len(T):],N))] for a,b in zip(A,d)],full=True)
    assert min(v)>0
    masses={T[i]:x for i,x in zip(J,v)}
    assert all(N[S.index(a)]>0 for t in masses for a in t)
    print('aggregate: OK',len(v),'nonzero triple masses')
    return dict(zip(S,N)),masses

def matrix(N,X):
    S=[t for t,x in N.items() if x]
    n=14
    Z=54*(n-3)*(n+4)
    W={a:7*a-3*n+2 for a in S}
    W['y']=8*n+4
    for a in S:X['y',a,a]=Q(W[a]**2*N[a],Z)
    N['y']=1;S.append('y')
    X['y','y','y']=Q(W['y']**2,Z)
    D=[[Q(32*N[i],3)*(i==j)+N[i]*N[j]*(Q(76,1938)-Q(19*W[i]*W[j],65*Z)) for j in S] for i in S]
    for t,x in X.items():
        for a,b,c in set(permutations(t)):
            D[S.index(a)][S.index(b)]-=x
    return S,D
def check(D):
    pivots=0
    while D:
        assert D==list(map(list,zip(*D)))
        p=D[0][0]
        if p<0 or (p==0 and any(D[0])):return False,pivots
        if p:pivots+=1
        D=[[D[i][j]-(D[i][0]*D[0][j]/p if p else 0) for j in range(1,len(D))] for i in range(1,len(D))]
    return True,pivots
def test(which):
    N,X=candidate(which)
    S,D=matrix(N,X)
    W={i:(116 if i=='y' else 7*i-40) for i in S}
    low=[[(Q(76,3)*N[i]*(i==j) - Q(76,3*1938)*N[i]*N[j] - Q(19*W[i]*W[j],65*54*11*18)*N[i]*N[j] - D[a][b]) for b,j in enumerate(S)] for a,i in enumerate(S)]
    return check(D),check(low)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    for which in range(3):
        up,low=test(which)
        print(which,'upper and lower PSD checks (passes, pivots)',up,low)
        assert up[0]==(which>0) and low[0]==(which==2)
    S,D=matrix(*candidate())
    assert D[S.index(4)][S.index(4)]<0


def other_labels():
    N,_=candidate(2)
    n=14
    c=Q(9*(n-3)*(n+4),5*(n-1)*(n+2))
    scale=Q(4*(n-1)*(n+2),3)
    third=5*c+3*c*c+c**3-Q(7,5)**3
    Z=54*(n-3)*(n+4); U=8*n+4; D=4+15*Q(U*U,Z)
    for a,t in N.items():
        W=7*a-3*n+2
        h=(Q(18*W*W+3*U*W,Z)+Q(8,5))/D
        third-=t*h**3
    T=[2432,160*c,12*c+10*c*c,third]
    from math import comb
    M=[sum(comb(i,j)*scale**j*T[j] for j in range(i+1)) for i in range(4)]
    assert M==[2432,78464,3994112,281298944]
    for K,H in [([2,4,6,8,18],[498,672,556,704,2]),([1,3,5,7,11,19],[686,207,20,1512,5,2])]:
        assert all(sum(k**(2*j)*m for k,m in zip(K,H))==z for j,z in enumerate(M))
    print('additional four moments pass on both formal parity lists')
if __name__=='__main__':other_labels()
