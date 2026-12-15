# SPDX-License-Identifier: Apache-2.0
"""Two ternary matrices from a flag in the plane of order three.

See FromFlag.md for the mathematics, sources and exact arithmetic bounds.
The only external dependency is NumPy. Python 3.10 or later is required.
"""
from collections import Counter
from itertools import combinations
import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

# Sections 1 and 3. Points use the low twelve bits, lines the high twelve.
# A codeword index is a twelve-bit vector of coefficients on the rows B.
D = {0,1,3,9}
infty = D-{0}
affine = set(range(13))-D
pairs = list(combinations(range(24),2))
both = list(range(1,13))

def points(S):
    return sum(1 << (i-1) for i in S)

def lines(S):
    return points(S) << 12

def on(i):
    return {(d-i)%13 for d in D}-{0}

def basis(i):
    if i in infty:
        return points(infty-{i}) | lines(on(i)|infty)
    return points(infty|{i}) | lines(on(i))


def span(rows, op=int.__xor__):
    words = [0]
    for r in rows:
        words += [op(w,r) for w in words]
    return words

B = [basis(i) for i in both]
assert all(b.bit_count()==8 for b in B)
assert all((b&c).bit_count()==4 for b,c in combinations(B,2))
code = span(B)
assert len(set(code))==4096
assert Counter(w.bit_count() for w in code)=={0:1,8:759,12:2576,16:759,24:1}
octads = [i for i,w in enumerate(code) if w.bit_count()==8]
omega = code.index(2**24-1)

def dual(mask):
    return sum(((b&mask).bit_count()&1)<<i for i,b in enumerate(B))

# The quadratic correction from intersections has no linear term here.
theta = [0]
for b in B:
    theta += [t ^ dual(b & code[i]) for i,t in enumerate(theta)]
assert theta[omega]==0 and all(theta[d]==theta[omega^d] for d in range(4096))
assert all(((d&theta[d]).bit_count() + code[d].bit_count()//4)%2 == 0 for d in range(4096))

# Pauli labels [translation (12 bits), phase (12), negative (1)].
Z = 1<<24
m = (1<<12)-1

def mul(x,y):
    return x^y^((((x>>12)&y&m).bit_count()&1)<<24)

def pauli(d,mask=0):
    return d | ((theta[d]^dual(mask))<<12)

def point(i):
    if i == 0: return 0
    if i in infty: return pauli(points({i}))
    return pauli(0,points({i}))

columns = [points({i}) | lines(on(i)) for i in sorted(infty)]
columns += [lines({j}) | points(on(j)) for j in sorted(infty)]
assert len(set(map(dual,columns)))==1
# The columns all have the dual coordinate of the infinity triple.
assert dual(columns[0]) == points(infty)
assert all(dual(points({i})) == points({i}) for i in affine)
assert omega == points(affine)


def star(i):
    if i==0: return pauli(omega,columns[0]) ^ Z
    if i in infty: return pauli(0,columns[0]^points(infty-{i}))
    j, = on(i) & infty
    return pauli(points({i}),points(on(j)-{i}))

# Check the simple bit-flip table in section 2, including the central sign.
for i in both:
    e = points({i})
    if i in infty:
        assert (point(i),star(i)) == (e,e<<12)
    else:
        j, = on(i) & infty
        assert (point(i),star(i)) == (e<<12, e | points(on(j)-{i})<<12)
assert span([star(i) for i in range(13)],mul)[-1] == 0
assert span([star(i) for i in sorted(D)],mul)[-1] == Z^omega


def image_basis():
    """Eliminate on both sides of the rotation, retaining central signs."""
    a = [point(i) for i in both] + [mul(star(i),star(0)) for i in both]
    b = [mul(point(i-1),point(12)) for i in both] + [mul(star(i-1),star(12)) for i in both]
    T = {}
    for x,y in zip(a,b):
        assert mul(x,x)==mul(y,y)==0
        for p,q in T.values():
            assert mul(x,p)^mul(p,x)==mul(y,q)^mul(q,y)
        while x%Z:
            k = (x%Z).bit_length()-1
            if k not in T:
                T[k] = x,y
                break
            p,q = T[k]
            x,y = mul(x,p), mul(y,q)
    assert len(T)==24
    def transform(x):
        y = 0
        while x%Z:
            p,q = T[(x%Z).bit_length()-1]
            x,y = mul(x,p),mul(y,q)
        return x^y
    assert list(map(transform,a))==b
    return [transform(1<<k) for k in range(24)]

F = image_basis()
lo,hi = span(F[:12],mul), span(F[12:],mul)

def singer(x):
    return (x&Z)^mul(lo[x&m],hi[(x>>12)&m])
for i in range(13):
    assert singer(point(i)) == mul(point(12),point((i-1)%13))
    assert singer(star(i)) == star((i-1)%13)
for i in range(24):
    a=1<<i
    for k in range(13): a=singer(a)
    assert a==1<<i

# The short labels indexed by a pair, signed octad, or signed coordinate.
single = [dual(1<<i) for i in range(24)]
representatives = [d for d in range(4096) if d<(d^omega)]

def labels():
    for d in (0,omega):
        for i,j in pairs:
            yield pauli(d,1<<i | 1<<j), 'pair', d,i,j
    for d in octads:
        ix = [i for i in range(24) if code[d]>>i&1]
        for k in range(64):
            k |= (k.bit_count()&1)<<6
            s = sum(1<<i for j,i in enumerate(ix) if k>>j&1)
            yield pauli(d ^ (omega if k.bit_count()&2 else 0),s),'octad',d,s
    for d in representatives:
        for i in range(24):
            t = ((code[d]>>i)^(code[d].bit_count()//4))&1
            yield pauli(d ^ (omega if t else 0),1<<i),'single',d,i
short = list(labels())
index = {a[0]:i for i,a in enumerate(short)}
assert len(short)==len(index)==98280
images = [singer(a[0]) for a in short]
perm = np.array([index[x%Z] for x in images])
sign = np.array([1-2*(x//Z) for x in images],dtype=np.int8)
assert np.array_equal(np.sort(perm),np.arange(len(images)))
assert all(mul(a[0],a[0])==0 for a in short)


def decode(label):
    """One Euclidean orientation of the line attached to a short label."""
    _,shape,d,r,*tail = short[index[label % Z]]
    if shape=='pair':
        v = np.zeros(24,dtype=np.int64)
        v[r], v[tail[0]] = 4, (4 if d else -4)
        return v
    v = np.array([1-2*((code[d]>>i)&1) for i in range(24)])
    if shape=='single':
        v[r] *= -3
        return v
    return (1-v)*np.array([1-2*((r>>i)&1) for i in range(24)])

def lattice():
    """Return the integral matrix 4R, congruent to R modulo three."""
    A = np.ones((24,24),dtype=np.int64)-4*np.eye(24,dtype=np.int64)
    AP = np.stack([decode(singer(s<<12)) for s in single])
    AP *= np.sign(AP@AP[0])[:,None]
    assert np.array_equal(AP@AP.T,A@A.T)
    # A = J - 4 I. 4 A^{-1} = J/20 - I.
    assert np.all(AP.sum(axis=0)%20==0)
    R = AP.sum(axis=0)//20 - AP
    assert np.array_equal(R.T@R,16*np.eye(24,dtype=np.int64))
    if np.linalg.matrix_power(R,13)[0,0]<0: R = -R
    assert np.array_equal(np.linalg.matrix_power(R,13),4**13*np.eye(24,dtype=np.int64))
    vectors = np.stack([decode(x[0]) for x in short])
    moved = vectors@R
    assert np.all((moved==4*vectors[perm]).all(axis=1)|(moved==-4*vectors[perm]).all(axis=1))
    return R

if __name__ == '__main__':
    print('Golay and 98,280 signed coordinates passed.')
    R=lattice()
    print('4R entries',Counter(R.ravel().tolist()),'trace',np.trace(R)/4)
    print('Spin row support', len(set(x&m for x in hi)))


def phase(x,t):
    return 1-2*((x//Z+((x>>12)&(t^x)&m).bit_count())&1)

def spin(both=False):
    """Build the intertwiner from the signed orbit of a fixed vector."""
    # hi contains the phase images and lo the translation images.
    diagonal = [x for x in hi if not x&m]
    t = next(t for t in range(4096) if all(phase(x,t)==1 for x in diagonal))
    orbit = {t^(x&m):phase(x,t) for x in hi}
    assert len(orbit)==64
    assert all(orbit[t^(x&m)]==phase(x,t) for x in hi)
    # Rows with the same support form a Walsh block up to signed indexing.
    groups = {}
    for d,x in enumerate(lo):
        key=min(k^(x&m) for k in orbit)
        groups.setdefault(key,[]).append(d)
    assert len(groups)==64 and all(len(g)==64 for g in groups.values())
    src = np.array(list(groups.values()))
    dst = np.array([sorted(k^(lo[g[0]]&m) for k in orbit) for g in src])
    assert np.array_equal(np.sort(dst.ravel()),np.arange(4096))
    H = np.zeros((64,64,64),dtype=np.int16)
    for i,g in enumerate(src):
        for j,d in enumerate(g):
            x=lo[d]
            H[i,j]=[orbit[int(k)^(x&m)]*phase(x,int(k)^(x&m)) for k in dst[i]]
    assert np.all(H@H.transpose(0,2,1)==64*np.eye(64))
    H = H.astype(np.float32) * (-1) # 1/8 in F_3
    def act(v):
        w = np.empty_like(v)
        w[dst]=(H.transpose(0,2,1)@v[src])
        return w
    # The thirteenth power centralizes Q, so one vector fixes the sign.
    v=np.zeros((4096,1),dtype=np.float32)
    v[0]=1
    w=v
    for _ in range(13): w=act(w)%3
    if w[0]==2:
        H[:] *= -1
        w=(-w)%3
    assert np.array_equal(v,w)
    if both:
        def transpose(v):
            w = np.empty_like(v)
            w[src] = H @ v[dst]
            return w
        return act, transpose
    return act


def trits(v):
    # Integer sums below 2**24 are exact in single precision.
    return (v.astype(np.int32)%3).astype(np.float32)


def act_u(R,S):
    """Return the action on a tuple (symmetric, short, minus, plus)."""
    inv = np.argsort(perm)
    signs = sign[inv]
    a=np.array(representatives)
    b=a^omega
    def U(v):
        A,L,minus,plus = v
        E=np.empty((4096,24),dtype=np.float32)
        # M=e_d+e_(d+Omega) and N=e_d-e_(d+Omega). Half is -1 in F3.
        E[a],E[b] = plus+minus,minus-plus
        F=S(E)@R
        return (trits(R.T@A@R), trits(L[inv]*signs),
                trits(-F[b]-F[a]), trits(F[b]-F[a]))
    return U


def act_x():
    """Triality in positive Pauli representatives, section 5."""
    i,j = np.array(pairs).T
    K = [k|((k.bit_count()&1)<<6) for k in range(64)]
    # Source modulation for the positive octad labels, with 1/8 = -1.
    H = np.array([[1-2*((1+(a&b).bit_count()+a.bit_count()//2)&1)
                   for b in K] for a in K], dtype=np.float32)
    assert np.all(np.linalg.matrix_power(H,3)%3==np.eye(64))
    parity = np.array([[1-2*((code[d]>>k)&1) for k in range(24)] for d in representatives],dtype=np.float32)
    invol = np.array([1-2*((code[d].bit_count()//4)&1) for d in representatives],dtype=np.float32)[:,None]
    def X(v):
        A,L,minus,plus=v
        # C below is the negative of the positive pair label in the note.
        B,C=L[:276],-L[276:552]
        T=L[552:-49152].reshape(759,64)
        W=L[-49152:].reshape(2048,24)
        A1=A.copy()
        A1[i,j]=A1[j,i]=(-B-C)%3
        L1=np.empty_like(L)
        L1[:276]=(A[i,j]-B+C)%3
        L1[276:552]=(A[i,j]+B-C)%3
        L1[552:-49152]=trits((T@H).ravel())
        L1[-49152:]=trits((plus*parity).ravel())
        return A1,L1,trits(W*invol),trits(minus*parity*invol)
    return X


def startstate(i=0,j=23):
    """By default, the off-diagonal elementary vector for P1 and L12."""
    A=np.zeros((24,24),dtype=np.float32)
    A[i,j]=A[j,i]=1
    return A,np.zeros(98280,dtype=np.float32),np.zeros((2048,24),dtype=np.float32),np.zeros((2048,24),dtype=np.float32)


def equal(v,w):
    return all(np.array_equal(x,y) for x,y in zip(v,w))


def period(v,word,bound):
    w=v
    for i in range(1,bound+1):
        for g in word:
            w=g(w)
        if equal(v,w):
            return i
    return None

if __name__=='__main__':
    X=act_x()
    S=spin()
    U=act_u(R.astype(np.float32),S)
    v=startstate()
    rng=np.random.default_rng(9876)
    v0=tuple(rng.integers(0,3,size=x.shape).astype(np.float32) for x in v)
    v0[0][:]=(v0[0]+v0[0].T)%3
    print('Random vector U,X periods',period(v0,[U],13),period(v0,[X],3),flush=True)
    for name,word in [('UX',[U,X]),('UXU²XU³X⁻¹',[U,X,U,U,X,U,U,U,X,X])]:
        print(name,period(v,word,119),flush=True)
