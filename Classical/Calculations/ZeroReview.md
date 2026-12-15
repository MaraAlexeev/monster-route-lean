# Independent check of the two zero contractions

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. **The strict test $|b(x)|>10/9$ passes under the stated hypotheses.** I checked [ZeroRows](ZeroRows.md) and [zero_rows.py](zero_rows.py), using the one-peak reduction, [MarkedCheck](MarkedCheck.md), [ThresholdRows](ThresholdRows.md) and [Exit13](Exit13.md) as inputs. These include the earlier recognition implications, fusion, full quartic symmetry, the expanded traces and the commutator identity. No second peak or parity assumption on the 2,432 states is needed for this improvement.

**At equality I found an exact formal solution.** It passes the two new contractions, all six old rows, the five traces, the two fusion filters, integral multiplicities, both matrix inequalities of [Index14](Index14.md) and even the [coupled equations](CoupledRows.md) with integral multiplicities on the other 2,432 states. The certificate below is a check of the limits of these equations. Realization by a cubic, existence of a sufficiently large value and existence of the initial tricritical stress all remain open.

## Vanishing and support

Write $m=m_w$ and $f=\omega-e$. The $p$-vacuum projection of $c(y,w)$ is $b=c(y,w)-z_a m$. In fact the component along $p$ vanishes since $(py,w)=0$. Tricritical fusion then leaves energies zero and $3/5$, and $(c(y,w),m_i)=\mu z_a(w,i)$ removes the whole latter space since $i\mapsto m_i$ is onto with squared scale $\mu$. The $p$-zero vectors $b,r$ preserve energies by zero translation. In particular $rb$ has energy zero, $rm$ has energy $3/5$ and $(r,bm)=(rb,m)=0$. The proof does not require the precise eigenvalue of $rm$.

In the [expanded triple trace](FourB.md#trace-inputs-and-dimensions) the term $5(rb,m)$ vanishes. Every remaining term has one of $(b,m),(r,m),(f,m)$ as a factor. The last pairing vanishes since $f=p+(f-p)$ has only energies two and zero. In the commutator pairing both $(r^2,bm)=2(rb,m)$ and $(rm,br)$ vanish. Thus the two contractions are indeed zero.

The common support of the matrix entries is inside $Y\times Y$. In detail $A_b$ preserves the $p$ decomposition and kills the one-dimensional line $v$ because $(b,c_v)=0$. On the other side $A_m$ annihilates the $p$-vacuum summand of $X$ by fusion, and its $Y$ compression is $\mu T_w$. The energy $1/10$ space $Y$ has an orthonormal eigenbasis for $A_r$ comprising $y$ and the transverse vectors. There is no need to resolve other eigenspaces of $A_r$.

By quartic symmetry and the decomposition $c_y=(2/7)p+B m_y+(D/14)r$, one has
$$
 A_b y=A_{c_y}w-z_a A_m y
 =\left(\frac1{35}+\mu Bz_a+\frac{D}{14}h_a-\mu z_a^2\right)w
 =\eta w.
$$
For transverse eigenvectors $u_i,u_j$, polarization gives the three contributions $(9/14)(z_a+z_i+z_j)(u_i,T_wu_j)$ before subtracting $\mu z_a(u_i,T_wu_j)$. This proves the indicated $\theta_{aij}$. No division by $\eta$ occurs.

In the triple trace the ordered entry at energies $s,t$ has weight $s$. Adding its transpose makes twice the full trace the ordered sum with weight $s+t$. The Frobenius pairing contributes $(s-t)^2$ directly. The two off-diagonal entries through $y$ therefore contribute $2\mu z_a\eta L(g,h_a)$ per unit $w$. Summing over an orthonormal basis of $E_a$ and dividing by $\mu$ gives precisely the two boxed rows in ZeroRows, including the sign on the multiplicity column. Empty eigenspaces give zero identities.

## Independent finite calculation

I ran the supplied checker with assertions enabled. Separately I extracted its integer vectors and evaluated all 605 dual coefficients and four targets by rational arithmetic. I enumerated every representative of each absolute Kac number for both minimal models and tested the two step-two fusion lists with the separate sum exceptions. I dropped only the top label $n$, which has no unequal pair surviving both tests and requires a positive squared-difference sum by [ThresholdReview](ThresholdReview.md). This recovers all the labels, namely $-10,-8,\ldots,12$ omitting zero at 14, $-11,-9,\ldots,13$ omitting $-1$ at 15 and $-12,-10,\ldots,14$ omitting zero at 16.

For each unordered triple I added one term per distinct permutation $(a,i,j)$. For the two new weights I used $2h_i\sqrt Z\,\theta_{aij}$ and $(h_i-h_j)^2\sqrt Z\,\theta_{aij}$ before permutation summation. This checks repeated slots independently of the script's factor of two. I transformed the older [six averages](MarkedCheck.md#six-equations-on-every-transverse-row) using $W_i=7i-3n+2$ and
$$
 7(i+j)=2(3n-2)-U/6 + \frac{ZD}{18}\frac{h_i-h_j}{W_i-W_j}
$$
on unequal pairs, where $U=8n+4$. The difference rows vanish for equal pairs. I shifted the five full traces after subtracting the $y$ line. Every coefficient and target agreed with the checker.

| Case | Triple columns | Equations × variables | Least coefficient and its triple | Right side |
|---|---:|---:|---|---:|
| 14 | 108 | $83\times119$ | $7748347/260$ at $(2,6,6)$ | $-190187493$ |
| 15, $N_{-7}\le29$ | 138 | $91\times151$ | $80662233/595$ at $(5,5,5)$ | $-70700446$ |
| 15, $N_{-7}\ge30$ | 138 | $91\times151$ | $9326617/595$ at $(7,7,7)$ | $-130156069$ |
| 16 | 171 | $110\times184$ | $64656/5$ at $(6,6,6)$ | $-131400430$ |

At 15 the slack equations are $N_{-7}+s=29$ and $-N_{-7}+s=-30$ with $s\ge0$. The split uses exactly the integrality of this multiplicity. In each case a nonnegative vector would give a nonnegative left side and a negative right side.

The cubic is odd. One absolute value above $10/9$ gives $B^2>100/81>32/27$, where both auxiliary roots exist. The index formula $32/27+392/(27(n-3)(n+4))$ decreases strictly for $n>3$ and gives $100/81$ at $17$. Thus $4\le n\le16$ under failed recognition, contradicted through 13 by the earlier arguments and through 16 here.

## A control at the boundary

At $n=17$ take the following multiplicities, setting all others to zero.

| Transverse label | $-7$ | $-5$ | $-3$ | $3$ | $5$ | $7$ | $9$ | $11$ | $15$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $N_a$ | 22 | 36 | 26 | 210 | 384 | 363 | 692 | 107 | 97 |

| Additional label | 2 | 4 | 6 | 10 | 12 | 20 |
|---|---:|---:|---:|---:|---:|---:|
| $P_k$ | 40 | 557 | 1290 | 430 | 114 | 1 |

All 67 allowed cubic masses on this support are positive, with minimum $1/5$. After restoring the line $y$, rational Schur complements give ranks 8 and 7 for the lower and upper matrix slacks. Of the 56 allowed mixed masses on this support, only $J_{-3,2,20}$ vanishes. The least positive mixed mass is $3/10$. Numerical searches suggested the free coordinates. The code below reconstructs all other entries exactly and checks all equations. Run it in this directory with assertions on. Column numbers start at zero within the full lists of cubic and mixed triples, respectively.

```python
from zero_rows import add_rows, Q
from threshold_rows import solve
from index14 import check
from itertools import permutations

A,d,T,S = add_rows(17)
N = dict(zip([-7,-5,-3,3,5,7,9,11,15], [22,36,26,210,384,363,692,107,97]))
I = [i for i,t in enumerate(T) if all(a in N for a in t)]
assert len(I)==67
fix = dict(zip([115,120,128,131,138,139,171,175,184,188,189,196,201,203],
               [2,4,27,108,33,15,12,128,973,3501,2562,260,162,93]))
rows = [[r[i] for i in I] + [b-sum(r[len(T)+j]*N.get(a,0)
         for j,a in enumerate(S))] for r,b in zip(A,d)]
rows += [[int(i==k) for i in I]+[Q(t,10)] for k,t in fix.items()]
v = solve(rows, full=True)
assert min(v)==Q(1,5)
X = {T[i]:x for i,x in zip(I,v)}

Z = 54*14*21
W = {a:7*a-49 for a in N}
for a in N:
    X['y',a,a] = Q(N[a]*W[a]**2,Z)
N['y'],W['y'] = 1,140
X['y','y','y'] = Q(140**2,Z)
L = list(N)
M = [[0]*len(L) for i in L]
for t,x in X.items():
    for a,b,c in set(permutations(t)):
        M[L.index(a)][L.index(b)] += x
lo = [[M[i][j]+Q(44*N[a],3)*(a==b)-Q(304*N[a]*N[b],3*1938)
       for j,b in enumerate(L)] for i,a in enumerate(L)]
hi = [[Q(32*N[a],3)*(a==b)-M[i][j]+N[a]*N[b]*
       (Q(76,1938)-Q(19*W[a]*W[b],65*Z))
       for j,b in enumerate(L)] for i,a in enumerate(L)]
assert check(lo)==(True,8) and check(hi)==(True,7)
print(len(I),min(v),check(lo),check(hi))

from coupled_rows import joint

A,d,T,S,J,K = joint(17,0)
P = {2:40,4:557,6:1290,10:430,12:114,20:1}
I = [i for i,(a,k,l) in enumerate(J) if a in N and k in P and l in P and i!=100]
assert J[100]==(-3,2,20) and len(I)==55
fix = dict(zip([64,85,91,109,119,138,141,145,189,192,194,199,204],
               [6,7,44,3,69,15,3,950,323,1454,276,1087,253]))
base = [X.get(t,0) for t in T]+[N.get(a,0) for a in S]
vec = base+[0]*len(J)+[P.get(k,0) for k in K]
rows = [[r[len(base)+i] for i in I]+[b-sum(x*y for x,y in zip(r,vec))]
        for r,b in zip(A,d)]
rows += [[int(i==k) for i in I]+[Q(t,10)] for k,t in fix.items()]
u = solve(rows, full=True)
assert min(u)==Q(3,10)
print(len(I),min(u))
```

One next test is to retain the quadratic forms in $w\in E_a$ before summing. For example, for this control the $J_{9,10,20}$ block is the trace of a nonzero positive semidefinite Gram matrix on $E_9$ of rank at most $P_{10}P_{20}=430<692$. It must have a kernel of dimension at least 262. The polarized equations must hold on that kernel too. Scalar replacement of every block by its average times the identity would violate this rank bound. This points to a concrete constraint to add, without asserting that the whole control fails it.

**Subsequent check.** The array above remains a valid control for the listed aggregate tests. Its single state with label 20 fails the [individual square test](FirstHigh.md), independently [checked here](PhysicalAudit.md). Other arrays at this index have not been excluded.
