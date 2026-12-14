"""Convenience exact checker of draft saved arrays using old mass controls."""
import runpy,sys
from pathlib import Path
from projection import ref,Q
from all_channels import sym
from paths import path
base=Path(__file__).resolve().parents[1]
ctrl=base.parent/'Cubic'/'control'/'check.py'
sys.path.insert(0,str(ctrl.parent))
sys.argv=[str(ctrl),'--global']
def load(example):
    data=runpy.run_path(str(base/'array'/f'{example}.py'))
    s=ctrl.read_text().split('if model:\n    # Gaussian')[0].replace(
        'v = Q(1) if model else Q(15)','v=Q(v)').replace(
        'from mass import mu, coefficients','pass').replace('10**14','10**16')
    data['__file__']=str(ctrl)
    exec(s,data)
    return data

def test(example):
    data=load(example)
    d,r,n,a,W=[data[z] for z in ['d','r','n','a','W']]
    U,H=ref.read_W(d,r,n,a,W)
    for p,q in [(-min(r),1),(max(r),-1)]:
        for kind in [path,sym]:
            M=kind(d,r,n,a,U,H,p,q)
            print(example,p,q,kind.__name__,ref.pivots(M),[i+1 for i,w in enumerate(M) if w[i]<0])
            if kind==path:
                K=[[sum(b**i*c**j*M[l][m] for l,b in enumerate(r) for m,c in enumerate(r)) for j in range(4,7)] for i in range(4,7)]
                if q==-1:
                    def cheby(x):
                        c0,c1=Q(1),x
                        for k in range(2,8):
                            c0,c1=c1,2*x*c1-c0
                        return c1
                    rem={k:cheby((2*x-min(r)-max(r))/(max(r)-min(r)))*((max(r)-min(r))/2)**7/64 for k,x in enumerate(r)}
                    ell=-Q(7,3)
                    cap=sum(rem[i]*rem[j]*(ref.A/(899-ell)*(U[i,j]-ell*(i==j)*d[i]-(ref.A-ell)*d[i]*d[j]/ref.N)-d[i]*d[j]*r[i]*r[j]/n) for i in rem for j in rem)
                    v=[9,-19,12]
                    bound=sum(v[i]*v[j]*K[i][j] for i in range(3) for j in range(3))+144*(a-p)*cap/n
                    print("Common polynomial upper bound",float(bound))
                    assert bound<(-Q(135,100) if example=="example1" else -Q(127,1000))

    return d,r,U,bound
if __name__=='__main__':
    d,r,U,z=test('example1')
    _,_,T,t=test('example2')
    y=[b**4*(9-19*b+12*b*b) for b in r]
    loss=sum((max(r)-b)*sum((U[i,j]-T[i,j])*y[j] for j in range(len(r)))**2/d[i] for i,b in enumerate(r))
    print("Loss for convex mixtures",float(loss))
    assert 0<=loss<Q(48,1000) and max(z,t)+loss/4<-Q(115,1000)
