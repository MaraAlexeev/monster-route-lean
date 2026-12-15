# SPDX-License-Identifier: Apache-2.0
"""A certified matrix competitor of dimension 48. Floating point merely
suggests a list. The checks from certify onward are integer or rational.
Python 3 with NumPy.
"""
import numpy as np
from fractions import Fraction as F

def seed():
    def square(i):
        a,b=divmod(i,7)
        return (2*a*b%7)*7+(b*b-a*a)%7
    sq={square(i) for i in range(1,49)}
    def chi(i,j):
        a,b=divmod(i,7)
        c,d=divmod(j,7)
        return 1 if (a-c)%7*7+(b-d)%7 in sq else -1
    C=np.ones((50,50))-np.eye(50)
    for i in range(49):
        for j in range(i):
            C[i,j]=C[j,i]=chi(i,j)
    assert np.array_equal(C@C,49*np.eye(50))
    A=C[1:49,1:49]
    B=C[1:49,[0,49]]
    W=(A+B@np.diag([1,-1])@B.T/np.sqrt(48))/7
    U=np.linalg.eigh(W)[1][:,24:]
    return np.einsum("ij,ik->ijk",U,U)

def orthogonal(X):
    X=(X+X.swapaxes(1,2))/2
    U=np.eye(24).ravel()/np.sqrt(24)
    return np.linalg.qr(np.column_stack((U,X[:47].reshape(47,-1).T)))[0].T.reshape(48,24,24)

def suggest():
    X=orthogonal(seed())
    for k in range(1100):
        R=np.einsum("ijk,ikl->jl",X,X)
        M=X.reshape(48,-1)
        P=(M.T@M).reshape((24,)*4)
        H=(P-P.transpose(0,3,2,1)).reshape(576,576)
        T=(X@R+R@X-2*X+2*(M@H).reshape(X.shape)).reshape(48,-1)
        Y=(T-(T@M.T)@M).reshape(X.shape)
        X=orthogonal((X-.22*Y)[1:])
    return X[1:]

def ss(x):
    return sum(int(i)**2 for i in x.flat)

def certify(X):
    scale=2**23
    assert X.shape==(47,24,24)
    assert np.max(abs(X))<1.01
    Y=np.rint(X*scale).astype(np.int64)
    assert np.array_equal(Y,Y.swapaxes(1,2))
    assert np.all(np.abs(Y)<=2*scale)
    eye=np.eye(24,dtype=np.int64)
    U=eye.ravel()
    Y=Y.reshape((47,576))
    # Integer intermediates are bounded by 576*4*scale^2 for the Gram
    # and 24*(47*12+1)*scale^2 for R, with room for subtractions.
    assert 24*(47*12+2)*scale**2<2**63
    G=Y@Y.T-scale**2*np.eye(47,dtype=np.int64)
    err=F(ss(G),scale**4)+F(2*ss(Y@U),24*scale**2)
    eta=F(1,100000)
    assert err<eta**2
    den=3*scale**2
    Q=(3*(Y.T@Y)+(scale**2//8)*np.outer(U,U)).reshape((24,)*4)
    R=np.einsum("abbc->ac",Q)
    a2=F(ss(R-2*den*eye),den**2)
    b2=F(ss(Q-Q.transpose(0,3,2,1)),den**2)
    assert a2<1 and b2<4
    hi=96+2*(a2+10*eta+25*eta**2)+b2+8*eta+4*eta**2
    assert hi<F(98334,1000)<F(2256,23)+F(1,4)
    print("certified upper bound",float(hi),"excess <",float(hi-F(2256,23)))

    assert a2<F(62,1000)**2
    # Q has denominator den. Exact compression to the 47 rounded columns,
    # using Python integers for large products. Use the action of the
    # sandwich map on symmetric inputs.
    W=Y.astype(object)
    R0=R.astype(object)
    Z=W.reshape(47,24,24)
    sandwich=Q.transpose(0,3,2,1).reshape(576,576).astype(object)
    J=2*(Z@R0+R0@Z).reshape(47,576)-4*(W@sandwich)
    N=J@W.T
    assert np.array_equal(N,N.T)
    unit=den*scale**2
    D=5*N-21*unit*np.eye(47,dtype=object)
    assert ss(D@D)<(3*unit)**4
    print("compressed operator deviation from 4.2 is below 0.6 on rounded columns")
    # Ensure an orientation avoiding all bad lines. Integer Markov test.
    prob=F(98280)
    for k in range(40):
        prob*=(F(20)+8*F(63,1000)+8*k)/(104+8*k)*F(5,4)
    assert prob<1
    print("orientation union bound",float(prob))

if __name__=='__main__':
    certify(suggest())
