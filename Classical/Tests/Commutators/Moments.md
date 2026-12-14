# Truncated moments and a quadratic inverse of the differential

Classical argument for review. Assume the table, positivity and mixed traces of [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) and the three identities of [Circle](Circle.md), with its positive definite form on the tensor space. We may work on any nonzero common invariant block of the coordinate operators. No moment comparison with a reference table is assumed.

Write $n=564$, $r=92$, $V=F_x$ and
$$
H=(V+2I)/3,\quad R=94/3,\quad h(t)=t(t-1)(t-8).
$$
Here $H$ is the **primary compression** of $16L_{(x+\omega)/48}$. Its radial value is $R$, even though the full operator has eigenvalue 32 on the uncentered axis.

## 1. A truncated moment functional, including the case of zero offset

Use the given block as $W$. Restrict $Y$ and all the $X_a$ to it. For $w\in W$ define symmetric tensors
$$
w_{s+1}=Yw,\qquad w_s=w,\qquad w_{k-2}=\operatorname{tr} w_k/n.
$$
For every admissible index we have
$$
m w_k=r w_{k-1}\quad(k\ge2),\qquad
(X_a w)_k=\partial_a w_{k+1}\quad(0\le k\le s).
$$
The first two product formulas are the two given contractions. All others follow by tracing disjoint slots. The insertion formulas start at $s$ by definition, at $s-1$ by $mX_a w=r\partial_a w$, and descend by tracing.

For polynomials define $[x_{a_1}\cdots x_{a_k}]$ to be the Riesz representative in $W$ of $w\mapsto w_k(a_1,\ldots,a_k)$, where $x_a=(x,a)$. Extend by linearity through degree $s+1$. Then
$$
[x_a p]=X_a[p]\quad(\deg p\le s),\qquad
[(x*x-rx)_a p]=[(x\cdot x-n)p]=0\quad(\deg p\le s-1).
$$
The degree $s$ brackets span $W$, so $[1]\ne0$. For degree at most $2s+1$, the rule
$$
\ell(pq)=\langle[p],[q]\rangle_W,\qquad \deg p\le s+1,\quad \deg q\le s
$$
is consistent. On monomials one may move a factor across using self-adjointness. At the largest degree one can exchange a factor from each side by moving one over, then moving the other back. Thus the product is symmetric in all slots. Normalize by $\ell(1)$ when taking averages.

A polynomial $p$ of degree $d\le s$ with $[p]=0$ has $[pu]=0$ for all multiples through degree $s+1$. Consequently $\ell(pu)=0$ whenever $d+\deg u\le 2s+1$. Below, a polynomial congruence at cost $D$ means the difference is a sum of such zero relations times polynomials, each product of degree at most $D$. Use the displayed defining degree for a relation even if restriction to the block lowers its degree.

Let $W_j$ be spanned by brackets through degree $j$. Every commutator annihilates $W_{s-1}$ by the insertion formulas, including at the last available step to degree $s+1$. Thus it suffices that
$$
\dim W_s/W_{s-1}\le1,
$$
since a skew-adjoint map supported on a space of dimension at most one vanishes. A zero affine bracket $[x_a-c]=0$ forces $X_a=cI$ on all of $W$ by multiplying through degree $s+1$. We may therefore use the smallest possible affine space $x=\rho+y$ with $y\in U$, $\rho\perp U$, obtained by removing all scalar coordinates. No nonzero affine polynomial of $y$ has zero bracket.

## 2. A quadratic inverse of the differential, valid at $s\ge3$

The following computation also supplies the needed spectral relation. Modulo the two quadrics, for polynomial primary vectors $u$ we have
$$
(u,(32H-H^2)u)\equiv\text{a sum of squares of degree at most }1+\deg u\text{ before squaring}.
$$
Indeed set $e=(x+\omega)/48$. Then $e^2\equiv2e$ and $H=16\operatorname{pr}_P L_e|_P$. The left side is congruent to
$$
256\big((e^2,u^2)-\|eu\|^2+\|\operatorname{pr}_{\mathbb R\omega}(eu)\|^2\big).
$$
The first difference is a fixed positive semidefinite quadratic form in the bivector of the primary parts of $e,u$ by [SharpSign §2](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative). This congruence costs $2+2\deg u$.

Use
$$
B=(H-I)(H-8I)-(R-1)(R-8)xx^t/n .
$$
Modulo the quadrics, $Hx\equiv Rx$. The first five primary traces give
$$
\operatorname{tr} p(H)\equiv\sum_{t=0,1,8,R}m_t p(t),\qquad
(m_0,m_1,m_8,m_R)=(96255,96256,4371,1)
$$
for every polynomial of degree at most five, at cost at most five. This follows by substituting $x*x=rx$ and $x\cdot x=n$ in the trace formulas. It is only a trace rule. It does not assume a diagonalization over a polynomial quotient.

Expanding and using the radial relation gives $\operatorname{tr} BHB\equiv0$ at cost five. Apply the sum of squares above to each column of $B$. The sum of $\|HB\|^2$ and those squares has zero moment, so $[HB]=0$ entrywise at $s\ge3$. Therefore
$$
h(H)\equiv h(R)xx^t/n=(3185/81)xx^t
$$
is a new zero-bracket relation of degree three. In particular
$$
\boxed{(2V-92I)\,\frac{-H^2-7H-120I+(3185/1242)xx^t}{11520}\equiv I.}
$$
This costs three by $(h(t)-1920)/(t-16)=t^2+7t+120$, $2V-92I=6(H-16I)$ and $Hx\equiv Rx$. Both orders of multiplication hold by transposition. Multiples of the difference have zero moment through degree $2s+1$.
