from fractions import Fraction as F
N=196883
A=F(13858,3)
M=F(92**2,564)
def vals(m,k):
    k=F(k)
    a=F(148,3)*k+F(1085,9)
    b=F(25,3)*k+F(224,9)
    d=b+(a-b)/(m-3)
    E=2*A*(A+k)
    U=m*A+m*(m-1)*k
    V=899*m*A+2697*m*(m-1)*k+m*(m-1)*(m-2)*(14*k+F(350,9))
    R=(m-2)*(A*k+4*b+(m-3)*d)+E
    W=m*(m-1)*R+A*(2*m+N)*U
    return (V*V-M*U*W)/m**6
def poly(m):
    c=vals(m,0); l=(vals(m,1)-vals(m,-1))/2; q=vals(m,1)-c-l
    return q,l,c
if __name__=='__main__':
    m=11000
    def star(k):
        a=F(148,3)*k+F(1085,9)
        b=F(25,3)*k+F(224,9)
        return b+(a-b)/(m-1)
    assert star(11)<121 and star(1)-star(0)<22
    q,l,c=poly(m)
    assert q<-53 and vals(m,-A/(m-1))>1084 and vals(m,11)>1064
    print("Concave quadratic for m=11000", q,l,c)
    print("Lower bounds at endpoints",1084,1064)
