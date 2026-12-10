"""Check all input vacuum Casimirs via the Virasoro action at charge 24."""
from five_point_check import K,cache,F

def add(*terms):
    d={}
    for a,t in terms:
        for v,b in t.items():d[v]=d.get(v,0)+a*b
    return {v:b for v,b in d.items() if b}

@cache
def act(m,w):
    # L_m on ordered negative modes, integers in w are positive.
    if m==0:return {w:sum(w)}
    if not w:return {(-m,):1} if m<=-2 else {}
    n=w[0];u=w[1:]
    if m<0 and -m>=n:return {(-m,)+w:1}
    # Commute L_m past L_{-n}, then restore PBW order.
    return add((m+n,act(m-n,u)),(2*(m**3-m) if m==n else 0,{u:1}),
               *((c,act(-n,v)) for v,c in act(m,u).items()))

def apply(m,t):
    return add(*((c,act(m,w)) for w,c in t.items()))

def vacuum(w):
    t={():1}
    for x in reversed(w):t=apply(-int(x,16),t)
    return t

if __name__=='__main__':
    lam={}
    for k in range(11):
        kap=add(*((v,vacuum(w)) for w,v in K[k].items()))
        lam[k]=add((1,kap),(-F(1,12),act(2-k,(2,))))
        if k==0:assert lam[k]=={():196883}
        for m in range(1,k+1):
            assert apply(m,lam[k])==add((m+k-2,lam[k-m])),(m,k)
    print('All positive Virasoro mode recurrences passed through weight ten.')
