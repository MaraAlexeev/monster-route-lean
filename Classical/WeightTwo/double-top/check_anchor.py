"""All-weight-two genus test with one current trace per prism."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from genus_weyl import datum, rows, rank
D=196884

def prism(data,n):
    t,_,powers=data
    lam=F(t,12)-2
    spectra=[F(t*t),0,t*lam**2,-t*lam**3/4]+powers
    sign=(-1)**(n-1)
    base=sum(comb(n-1,j)*(2*spectra[j]-spectra[j+1]) for j in range(n))
    vacuum=((1+t-lam)**(n-1)-(1-lam)**(n-1))*(2+lam)
    alt=(1-lam/2)**(n-1)*(-(1+sign)*lam/2-2)*t-2*(t*(t-1)//2-t)
    return base+vacuum+alt

def tests(g):
    for size in range(3):
        for ns in combinations_with_replacement(range(2,14),size):
            r=g-sum(n+1 for n in ns)
            if r>=0:
                for j in range(1,max(1,r)+1):
                    yield ns,r,j

def evaluate(data,test):
    t,_,_=data
    ns,r,j=test
    z=F((D+(3**j-1)*t)*(D+2*t)**(r-j)) if r>0 else F(1)
    for n in ns:z*=prism(data,n)
    return z



def first_independent(matrix, p):
    selected = []
    pivots = {}
    for i,row in enumerate(matrix):
        v = [q.numerator*pow(q.denominator,-1,p)%p for q in row]
        for j,a in enumerate(v):
            if not a:
                continue
            if j not in pivots:
                pivots[j] = [b*pow(a,-1,p)%p for b in v]
                selected.append(i)
                break
            v[:] = [(b-a*c)%p for b,c in zip(v,pivots[j])]
    return selected

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    examples=[(0,{},[F(0)]*10)]+[datum(r) for r in rows]
    for g,expected in [(13,(123,56)),(14,(156,71))]:
        mat=[[evaluate(data,test) for data in examples] for test in tests(g)]
        dimensions=len(mat),rank(mat,1_000_000_007)[0]
        print(g,'handles, rows and rank',dimensions)
        assert dimensions==expected
    chosen=first_independent(mat,1_000_000_007)
    square=[mat[i] for i in chosen]
    print('Independent rows (1-based)',[i+1 for i in chosen])
    for p,det in [(1_000_000_007,776340561),(65537,46300)]:
        value=rank(square,p)
        print('Genus 14 selected minor',p,value)
        assert value==(71,det)
    import sys
    if '--compare' in sys.argv:
        from check_word import generate
        assert mat==[row for _,row in generate()]
        print('All 11076 entries match the independent eigenvalue calculation.')
