"""Degree-two multiplication matrices cannot have a joint eigenvector."""
from fractions import Fraction as F
N=196883
n=F(47,192)
b=F(23,12)
A=F(13858,3)
h=F(155,3)
ell=-F(7,3)
c=F(15,2365173384863744)
d=F(401,624405773604028416)
spectrum=[(b,1),(-F(1,24),96255),(F(11,24),4371),(F(1,48),96256)]
ev=[F(47,17158144)/9,F(529,59444389888)/9,F(147,861943653376)/9,F(705,33184830654976)/9]
assert ev[0]==n*n/N and ev[1]==b*b*n/(N*A)
alpha=F(269,58275800174592)
beta=F(367,796435935719424)
assert ev[2]==(2*alpha+2*beta*h)/3 and ev[3]==(2*alpha+2*beta*ell)/3
S=F()
for t,dim in spectrum:
    r=n if t==b else 0
    one=n/N
    p=b*t/A
    g=(t*t-A*one-899*p-ell*(r-one-p))/(h-ell)
    components=[one,p,g,r-one-p-g]
    assert sum(components)==r
    H=sum(x/y for x,y in zip(components,ev))
    m=(c*n*(b+3*t)+d*(4*t**3+4*b*t*t+2*b*b*t))/10
    if t==b: m=c*b*n+d*b**3
    print(t,H,m)
    S+=dim*H*m
print('Required',n**3,'actual',S,'ratio',S/n**3,float(S/n**3))
assert S<n**3
assert ev[0]==((N+2)*alpha+2*A*beta)/3
assert ev[1]==(2*alpha+beta*(A+1798))/3
assert (6*A*c+8*F(2050,9)*d)/20==b*alpha
assert (12*c+(4*A+8*899+8*F(644,3))*d)/20==b*beta
assert ((2*N+12)*c+(8*A+8*899)*d)/20==n*ev[1]/b
assert S/n**3==F(966662554589,56223891608885)
print('Contractions and exact ratio verified.')
