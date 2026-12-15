# SPDX-License-Identifier: Apache-2.0
"""Short direct certificate. Only integer addition and swaps of six places."""
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
N = '0123456789abc'
D = [[(i-1) % 12, (i+1) % 12] + ([12] if i % 4 == 0 else [])
     for i in range(12)] + [[0,4,8]]
H = dict(A='01234c', B='0ba98c', C='45678c')
def vec(s): return [int(ch) for ch in s.replace('.', '0')]
def act(x,w):
    x = x[:]
    for j in w:
        i = N.index(j)
        x[i] = sum(x[k] for k in D[i]) - x[i]
    return x
def turn(key):
    h = H[key[0]]
    # An ordinary permutation carrying slots 1,3 to the requested ones.
    p, g = [1,3], ''
    for i in ([1,0] if int(key[3])>=3 else [0,1]):
        b = int(key[2+i])
        while p[i] != b:
            k = p[i] - (p[i] > b)
            p = [2*k+1-j if j in (k,k+1) else j for j in p]
            g += h[k]
    assert p == list(map(int,key[2:]))
    w = ''.join(h[j] for j in (0,5,2,1,4,3))*4
    return g[::-1] + (w if key[1]=='-' else w[::-1]) + g

def inner(x,y):
    return sum(x[i]*(2*y[i]-sum(y[j] for j in D[i])) for i in range(13))
def do(x,table):
    for line in table.strip().splitlines():
        key,w = line.split()
        w = w.replace('-','')
        x = act(x,w[::-1])
        if key[0] in H:
            x = act(x,turn(key))
        else:
            a,b = pairs[key[:2]][::(1 if key[-1]=='+' else -1)]
            assert inner(x,a)==1 and inner(x,b)==-5
            x = [r-s+t for r,s,t in zip(x,a,b)]
        x = act(x,w)
    return x
# The shared edge is 4-c. The two other paths from 4 to c have length five.
a,b = vec('1...221.1...2'),vec('1.122...1...2')
ec = vec('............1')
assert a == act(ec,'840c5645') and b == act(ec,'840c3423')
assert do(b,'''
C-24 342574653423645
A+24 8574653423645
C+13 0134653423645
A-35 53645
''') == a

def dual(x):
    return [x[N.index(k)] for k in '3210c87659ab4']
def rot(x,n): return [x[(i-4*n)%12] for i in range(12)] + x[12:]
pairs = {}
for n in range(3):
    pairs['F'+str((n+1)%3)] = rot(a,n),rot(b,n)
    pairs['D'+str((n+1)%3)] = rot(dual(b),n),rot(dual(a),n)
for u,v in pairs.values():
    assert inner(u,v)==-4 and inner(u,u)==inner(v,v)==2
assert do(vec('1111......11.'),'''
A-45 -
F0- 31b21a0c210c84ac
D0- 42831a0c210c84ac
F0+ 91b31a0c210c84ac
B+25 43210c84ac
B-45 76813068b78210c84ac
D2+ 40a560cb08c813068b78210c84ac
F2+ 97b5ab60cb08c813068b78210c84ac
D2- 4065ab60cb08c813068b78210c84ac
F2- 7596ab60cb08c813068b78210c84ac
F0- 31ba98c0985c768b78210c84ac
D0- 428a3298c0985c768b78210c84ac
F0+ 91ba3298c0985c768b78210c84ac
D0+ 84a93298c0985c768b78210c84ac
B-15 12c768b78210c84ac
C-01 -
''') == vec('....111111...')
print('Four hexagon operations prove the D6 move. Sixteen operations prove deflation.')

# Verify the human-readable tables as well.
"""Independent check by explicit words, including all graph relabellings."""
from itertools import combinations
from pathlib import Path


def play(x,w):
    for j in w:
        i=N.index(j)
        x=x[:i]+[sum(x[k] for k in D[i])-x[i]]+x[i+1:]
    return x
def mat(w):
    return tuple(tuple(play([int(j==i) for i in range(13)],w)) for j in range(13))
def rel(h):
    return ''.join(h[k] for k in (0,5,2,1,4,3))*4
for h,labels in H.items():
    kwords={mat(turn(h+sign+str(i)+str(j))) for i,j in combinations(range(6),2)
            for sign in '-+'}
    assert len(kwords)==30
    for r in [labels,labels[::-1]]:
        for i in range(6):assert mat(rel(r[i:]+r[:i])) in kwords

rows=[t.strip().split() for t in Path(__file__).with_name('TreeMoves.md').read_text().splitlines() if t.startswith('    ') and ' = ' not in t]
assert len(rows)==20
def conj(g,w):return w[::-1]+g+w
def table(rows,tree=None):
   out=''
   for k,w in rows:
      z=turn(k) if k[0] in H else tree[k]
      out+=conj(z,w.replace('-',''))
   return out
first=table(rows[:4])
assert play(b,first)==a
u=conj('c','840c5645')
v=conj('c','840c3423')
assert mat(conj(v,first))==mat(u)
def rotate(w,n):return ''.join(N[(N.index(i)+4*n)%12] if i!='c' else i for i in w)
def dual(w):return w.translate(str.maketrans(N,'3210c87659ab4'))
tree={}
for n in range(3):
    for typ,t in [('F',u+v),('D',dual(v+u))]:
        key=typ+str((n+1)%3)
        tree[key+'+']=rotate(t,n)
        tree[key+'-']=tree[key+'+'][::-1]
second=table(rows[4:],tree)
assert play(vec('1111......11.'),second)==vec('....111111...')
assert mat(conj(conj('a','b0123'),second))==mat(conj('4','56789'))
print('Literal checks passed for all cyclic readings, two D6 reflections and the two six-node end swaps.')
