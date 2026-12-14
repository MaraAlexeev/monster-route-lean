from fractions import Fraction as F
types=[(256,256),(32,256),(0,256),(13,13),(4,4),(8,0),(4,32),(6,6),(5,13)]
M=[[F(z) for z in [1,p,p*p,p**3,p**4,r,p*r,p*p*r,int(i==0)]] for i,(p,r) in enumerate(types) if i!=2]
for i in range(8):
    j=next(j for j in range(i,8) if M[j][i])
    M[i],M[j]=M[j],M[i]
    M[i]=[v/M[i][i] for v in M[i]]
    for j in range(8):
        if i!=j:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
C=[row[-1] for row in M]
print(C)
for i,(p,r) in enumerate(types):
    v=sum(x*y for x,y in zip(C,[1,p,p*p,p**3,p**4,r,p*r,p*p*r]))
    print(i,v)
    assert i==2 or v==int(i==0)
M=[[F(z) for z in [1,p,p*p,p**3,p**4,r,p*r,p*p*r]]for p,r in types if p!=256 and p!=4]
for i in range(6):
    j=next(j for j in range(i,6) if M[j][i])
    M[i],M[j]=M[j],M[i]
    M[i]=[v/M[i][i] for v in M[i]]
    for j in range(6):
        if i!=j:M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
for i in range(6,8):
    print([m[i] for m in M])
def quartet(p,r):return F(13*p**4-3952*p*p+34944*p-79872+(424+66*p-43*p*p)*r,54867456000)
def A(p):return 13*p*(p-8)*(p*p+12*p-192)
def B(p):return -p*(43*p+106)
def H(p):return 28*p**4-5693*p**3+32528*p*p+626432*p-4293120
def J(p):return 12675*p+16770
for i,(p,r) in enumerate(types):
    assert quartet(p,r)==(F(1,1913625) if i==2 else int(i==0))
    assert (p-4)*(A(p)+r*B(p))==14046068736000*int(i==0)
    assert (p-4)*(H(p)+r*J(p))==252*(H(256)+256*J(256))*int(i==0)
    assert (p-4)*(A(p)+r*B(p))==quartet(p,r)*54867456000*p
for p in range(7):
    assert A(p)*J(p)-H(p)*B(p)==1204*p*(p-5)*(p-6)*(p-8)*(p-13)*(p-32)
print("Second diagonal",252*(H(256)+256*J(256)))
for p in range(4):
    assert 91*(p-8)*(p*p+12*p-192)-(43*p+106)*(1792-512*p+2*p*p)==1524096000+12284064*(p-256)+26008*(p-256)**2+5*(p-256)**3
print("Conjugate-axis inequality verified.")
