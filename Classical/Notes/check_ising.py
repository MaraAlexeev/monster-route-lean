# SPDX-License-Identifier: Apache-2.0
from fractions import Fraction as F
from math import comb

A=F(13858,3)
r=F(1,16)
h=F(1,2)
def traces(c):
    c=F(c)
    shift=c/12
    N=c/2-c*c/48
    l=2-2*shift
    m=[196883,0,A*N,899*l*N,F(644,3)*l*l*N+F(2050,9)*N*N,F(175,3)*l**3*N+F(1075,9)*l*N*N]
    transverse=[sum(comb(i,j)*shift**(i-j)*m[j] for j in range(i+1))-(l+shift)**i for i in range(6)]
    return transverse

def polynomial(c):
    t=traces(c)
    return t[5]-2*(h+r)*t[4]+(h*h+r*r+4*h*r)*t[3]-2*h*r*(h+r)*t[2]+h*h*r*r*t[1]

def interpolate(values):
    a=[F(0)]*len(values)
    p=[F(1)]
    for i in range(len(values)):
        s=values[0]
        for k in range(i+1):
            a[k]+=s*p[k]
        values=[x-y for x,y in zip(values[1:],values)]
        p=[(x-i*y)/(i+1) for x,y in zip([0]+p,p+[0])]
    return a

def check():
    print('Charge 2',traces(2))
    assert traces(2)==[196882,32812,9700,4396,2500,1612]
    p=interpolate([polynomial(i) for i in range(6)])
    print('Charge polynomial',p)
    q=[-p[0]]
    for i in range(1,5): q.append(2*q[-1]-p[i])
    assert 2*q[-1]==p[5]
    print('Divided by 2c−1',q)
    print('Bernstein', [sum(q[j]*h**j*comb(k,j)/comb(4,j) for j in range(k+1)) for k in range(5)])
    print('Transverse Ising',traces(h))
    assert all(traces(h)[i]==F(96256)*h**0*r**i+4371*h**i+96255*(i==0) for i in range(6))
    c=h
    s=c/12; N=c/2-c*c/48; l=2-2*s
    b=h-s
    def tree(word):
        left=word[:2].count('x')
        middle=word[2]=='x'
        right=word[3:].count('x')
        if left==2 or right==2:return b*l*l
        if middle:return b*b*l
        return b**3
    def metric(word):
        return l*N if word[:2]=='xx' else N*b if word[:2]=='yy' else 0
    def c5(word):
        total=0
        for i in range(5):
            u=word[i:]+word[:i]
            get=lambda o: ''.join(u[int(a)-1] for a in o)
            total+=F(89,3)*tree(get('12345'))+4*tree(get('14325'))-22*tree(get('15324'))
            total+=F(185,9)*metric(get('12345'))+F(10,3)*metric(get('13245'))
        return total
    T=[A,899*b,F(496,3)*l*b+F(148,3)*b*b+F(965,9)*N]
    U=[899*b,F(992,3)*b*b-116*l*b+F(40,3)*N,c5('yyxyx')]
    P=lambda z:z*(z-h)
    Q=lambda z:z-r
    S=sum(p*(u+(s-r)*t) for p,t,u in zip([P(s),2*s-h,1],T,U))
    print('T,U',T,U)
    print('Primary shifted trace',S)
    print('Rank one correction',P(l+s)*Q(h)*b*b/N)
    transverse=S-P(l+s)*Q(h)*b*b/N
    print('Transverse residue',transverse)
    assert transverse==0
    assert P(2)*Q(h)*h*h/(h/2)==F(21,16)
    assert P(r)*Q(h)==-F(49,4096)
if __name__=='__main__':check()

def other_checks():
    # A second mixed trace kills the H,H,H term.
    a,b,r,s,n=F(23,12),F(11,24),F(1,48),-F(1,24),F(47,192)
    T=[A,899*b,F(496,3)*a*b+F(148,3)*b*b+F(965,9)*n]
    U=[899*b,F(992,3)*b*b-116*a*b+F(40,3)*n,-F(11155,2304)]
    k=sum(p*(u-s*t) for p,t,u in zip([s*r,-s-r,1],T,U))
    axis=((a-s)*(a-r)*(b-s)+(b-s)*(b-r)*(a-s))*b*b/n
    assert k==axis==F(847,432)
    assert F(10,3)-14*F(10,87)==F(50,29)
    assert F(542)-14*F(788,29)==F(4686,29)
    assert F(10,3)*n+542*r*r-14*a*r==F(63,128)
    assert (F(644,3)*2-899)==-F(1409,3)
    assert 2*F(496,3)-2*899+A==3152
    print("Second transverse residue",k-axis,"sign constants verified")
    assert interpolate([1024*polynomial(i) for i in range(6)])==[-17298,30543,1160,14324,-1088,448]

if __name__=='__main__':
    other_checks()
