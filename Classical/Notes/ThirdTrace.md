# The third trace already fixes the missing products

[Shorter proof with fourth traces](MixedRigidity.md) · [Frame coordinates](FollowTheTurn.md) · [Exact arithmetic check](check_third_trace.py)

**Proposed strengthening for independent review.** With the grading, positive invariant metric and common actions of [the fourth-trace argument, §1](MixedRigidity.md#1-exactly-what-is-supplied), equality of the third traces on two inputs from $A$ and one from $U$ suffices. Every mixed product then agrees with the reference up to one common sign. Reversing one letter corrects that sign.

The key is to average over a carefully weighted set of neighboring momentum lines. The third traces determine both sides of an inequality for this average. Equality puts all the unknown multiplication matrices in a single family with **one common right factor**. Symmetry then makes that factor scalar.

## 1. Which traces enter

Keep $K=U\oplus A$, $W=B\oplus C=E\otimes S$, $\dim E=24$, $\dim S=4096$. All products involving $U$ are given. Invariance and the grading determine the products inside each letter, in particular the whole product on $K$. Thus the trace hypothesis on the full algebra implies

```math
\operatorname{tr}_W(M_a M_u M_{a'})
=\operatorname{tr}_W(M_a^0 M_u M_{a'}^0)
\qquad(a,a'\in A,\ u\in U)
\tag{1}
```

by subtracting the known trace on $K$. Here $M$ denotes multiplication on $W$, and $0$ marks the reference. This also follows from [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16) whenever both tables satisfy the third trace formula, since its right side uses only data on $K$. Inserting $u=\omega/2$ gives the second traces. We use (1) alone.

Use **unit vectors** $x$ in this note. The actual momentum is $2x$ in the Leech lattice $\Lambda$. Let $X$ consist of both orientations of every unit direction with $2x\in\Lambda\setminus L$ of squared length four. Put

```math
P_x=xx^t,\qquad H_x=I-8P_x,\qquad
g_x=\gamma_{2x},\qquad D_x=M_{v_{2x}}/c_{2x}.
```

As in [Seysen, (10.1.6)–(10.1.7)](https://arxiv.org/pdf/2002.10921#page=33), $D_x^0=H_x\otimes g_x$ in the reference coordinates. Each $g_x$ is a symmetric orthogonal involution. Use the same line vector, matrix representative and nonzero normalization for $x$ and $-x$. By invariance $D_x$ is symmetric. Define

```math
F_x=(I\otimes g_x)D_x,\qquad F_x^0=H_x\otimes I.
```

The placement of the spin factor matters. Suppose $x\cdot y=1/2$ and set $z=x-y$. Then $z$ is unit and $2z\in L$, so $H_z\otimes g_z$ is known multiplication up to a fixed nonzero factor. Since the labels add modulo two, $g_xg_y=\sigma_{xy}g_z$ with $\sigma_{xy}=\pm1$. Hence

```math
\operatorname{tr}\big(F_x^t(H_z\otimes I)F_y\big)
=\sigma_{xy}\operatorname{tr}\big(D_x(H_z\otimes g_z)D_y\big).
\tag{2}
```

The sign is identical for both tables. By (1) the left side equals its reference value, $4096\cdot112$. Indeed the three projections have pair traces $1/4$ and triple trace $-1/8$, giving $24-24+64(3/4)+512/8=112$.

For any symmetric operator $J$ on $E$, the oscillators in $U$ realize $J\otimes I$. Thus (1) also fixes

```math
\operatorname{tr}\big(F_x^t(J\otimes I)F_x\big)
=\operatorname{tr}\big(D_x(J\otimes I)D_x\big).
\tag{3}
```

Only $J=P_x,I-P_x$ will be needed.

## 2. A weighted graph on oriented momenta

In an orthonormal frame, write a vertex as $(k,w)$ with $1\le k\le24$ and $w$ in the binary Golay code $\mathcal C$ of dimension 12. Its coordinates are

```math
x_i=\frac{(-1)^{w_i}(1-4\delta_{ik})}{\sqrt{32}} .
```

This is [the frame description](FollowTheTurn.md#the-49152-ordinary-lines) divided by two. The all-ones word interchanges the orientations. For every octad $O$ use the following undirected edges from $(k,w)$.

| Other endpoint | Condition | Weight |
|---|---|---:|
| $(k,w+O)$ | $k\notin O$ | 7 |
| $(l,w+O)$ | $l\ne k$ and $k,l\in O$ | 6 |

Both give $x\cdot y=1/2$ by substitution. Give all other pairs weight zero, including changes of position alone. Every five positions belong to exactly one octad, as [proved by puncturing the code](FollowTheTurn.md#from-lines-to-vectors-in-at-most-three-products). Counting five-sets through $j$ given positions gives the octad counts

```math
(\lambda_0,\ldots,\lambda_5)=(759,253,77,21,5,1).
```

Thus the degree is $d=7\cdot506+6\cdot23\cdot77=14168$. Write $P$ for the transition operator dividing edge weights by $d$. Averages over $x$ are uniform, and $y$ has this conditional distribution given $x$. The joint law is symmetric.

**Two moments.** These weights give

```math
\mathbb E[y\mid x]=x/2,\qquad
\mathbb E[yy^t\mid x]=(3I+20P_x)/92.
\tag{4}
```

To check this, remove the common coordinate signs $w$. The new distinguished position is $k$ with probability $1/4$ and each other position with probability $3/92$. The coordinate $\sqrt{32}y_k$ is $-3$ in the first case and $-1$ otherwise. The other coordinates have equal means, so $x\cdot y=1/2$ determines them. The diagonal second moments are $(1+8\Pr(l=i))/32$, with $l$ the new distinguished position. Off the diagonal there are just two values, for pairs through $k$ and pairs away from $k$. Indeed the octad counts for any pattern of inclusion and exclusion on at most four positions depend only on the pattern, by inclusion-exclusion. The equation $\mathbb E[yy^t\mid x]x=x/4$ fixes first the entries through $k$ and then the others. The displayed matrix has these diagonals and satisfies this equation.

**Two spectral bounds.** For real functions on $X$ with uniform inner product,

```math
\begin{aligned}
\langle f,Pf\rangle&\le\tfrac12\|f\|^2
&&\text{if } f(-x)=-f(x),\\
\langle f,Pf\rangle&\le\tfrac{3850}{14168}\|f\|^2
&&\text{if } f(-x)=f(x),\quad \mathbb E f=0.
\end{aligned}
\tag{5}
```

Here is a small calculation proving both bounds. Fourier expansion in $w$ splits $dP$ into matrices of size 24. Each character is $\chi_T(w)=(-1)^{|T\cap w|}$ with $|T|\le4$. Indeed the code is self-dual, and in each coset one can reduce a word to weight at most four by correcting at most three positions after puncturing, then restoring the missing position. Puncturing gives a perfect radius-three code since the minimum distance is at least seven and $4096(1+23+253+1771)=2^{23}$. Character parity under reversal is $(-1)^{|T|}$.

The matrix entries are $7\sum_{O\not\ni k}\chi_T(O)$ on the diagonal and $6\sum_{O\supset\{k,l\}}\chi_T(O)$ off it. The table records both possible diagonal positions and the three possible off-diagonal positions.

| $\#T$ | In, diagonal | Out, diagonal | Both in | One in | Both out | Upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | — | 3542 | — | — | 462 | 3080 on constants' orthogonal complement |
| 1 | 3542 | 1078 | — | $-462$ | 210 | 7084 |
| 2 | 1078 | 182 | 462 | $-210$ | 78 | 3850 |
| 3 | 182 | $-42$ | 210 | $-78$ | 18 | 2240 |
| 4 | $-42$ | $-42$ | 78 | $-18$ | $-18$ or 78 | 636 |

For example, to sum the character over octads containing a set $R$, expand the product of $1-2\mathbf1_{i\in O}$ for $i\in T\setminus R$. This gives

```math
(-1)^{|T\cap R|}\sum_{J\subseteq T\setminus R}(-2)^{|J|}
\#\{O: R\cup J\subseteq O\}.
```

Use $R=\varnothing$ minus $R=\{k\}$ for the diagonal, and $R=\{k,l\}$ off it. Only the bottom right case reaches six positions. Its value is 78 precisely when the six lie in one octad. In the last row each position has three off-diagonal entries equal to 78. For a position outside $T$, they are the three remaining points in the unique octad through that position and $T$.

For the zero character the matrix has constant off-diagonal entries, giving the stated eigenvalue away from constants. For each other character bound the eigenvalues in absolute value by the largest row sum of absolute entries after diagonal similarity. Weight positions inside and outside $T$ in ratios $3:1$, $2:1$, $1:1$, $1:1$ respectively, multiplying each entry by the column weight divided by the row weight. For example, the second nontrivial block has row bounds $1078+462+22\cdot210/2=3850$ and $182+4\cdot210+21\cdot78=2660$. Dividing by $d$ proves (5). In particular the graph is connected.

## 3. The equality case of an inequality for vector fields

Take any even field $u_x\in E$ on $X$. Write $u_x=a_x x+v_x$ with $v_x\perp x$. Then $a$ is odd and $v$ even. We claim

```math
\mathbb E_{x,y}\big[u_x^t H_{x-y} u_y\big]
\ \le\ \frac{11}{7}\mathbb E_x a_x^2
+\frac{35}{23}\mathbb E_x\|v_x\|^2,
\tag{6}
```

with equality precisely for $u_x=H_x c$ for a fixed vector $c\in E$.

First verify that these fields lie in the kernel of the difference of the two self-adjoint operators. The left operator sends $u$ to $\mathbb E[H_{x-y}u_y\mid x]$ and the right operator multiplies by $R_x=(11/7)P_x+(35/23)(I-P_x)$. By (4), for $z=x-y$,

```math
\mathbb E[P_z\mid x]=\mathbb E[P_y\mid x],\qquad
\mathbb E[P_zP_y\mid x]
=\tfrac12\big(\mathbb E[P_y\mid x]-P_x/2\big)
```

since $z\cdot y=-1/2$. Expanding gives

```math
\mathbb E[H_z H_y\mid x]
= -11P_x+\tfrac{35}{23}(I-P_x)=R_xH_x.
\tag{7}
```

Therefore subtracting a field $H_x c$ leaves the difference in (6) unchanged, including all cross terms. We can choose $c$ to make the new $v$ have mean zero. Indeed $\mathbb E P_x=I/24$ by the coordinate formula and pairwise independent signs of the code, so the perpendicular component of $H_x c$ has mean $23c/24$.

For this residual field the left integrand expands as

```math
\tfrac52 a_x a_y
-3(a_x v_y\cdot x+a_y v_x\cdot y)
+v_x\cdot v_y+8(v_x\cdot y)(v_y\cdot x).
```

Write $s^2=\mathbb E a_x^2$ and $t^2=\mathbb E\|v_x\|^2$. By (4), $\mathbb E(v_x\cdot y)^2=(3/92)t^2$. Apply (5) to $a$ and to the coordinates of $v$, and Cauchy–Schwarz to the mixed terms and the last term. The left side is at most

```math
\tfrac54 s^2+6\sqrt{3/92}\,st
+\left(\tfrac{3850}{14168}+\tfrac{24}{92}\right)t^2 .
```

The difference from the right side is strictly positive unless $s=t=0$, since

```math
\left(\tfrac{11}{7}-\tfrac54\right)
\left(\tfrac{35}{23}-\tfrac{3850}{14168}-\tfrac{24}{92}\right)
>\tfrac{27}{92}.
```

This proves both the bound and its equality case.

## 4. The common factor and the sign

Apply (6) to every column of $F_x$, taking each output spin coordinate separately. These fields are even. Summed over the columns and spin coordinates, the left side is the edge average of (2), and the right side is the vertex average of (3) with $J=R_x$. Both agree with the reference, which attains equality by $F_x^0=H_x\otimes I$. Every individual difference is nonnegative, so every field has the equality form. Combining their constant vectors gives one real operator $Q$ on $W$ with

```math
F_x=(H_x\otimes I)Q,\qquad D_x=T_x Q,\qquad T_x=H_x\otimes g_x .
```

We now use symmetry. Since $T_x Q=Q^tT_x$ and $T_x$ is invertible, $Q$ commutes with every $T_x^{-1}T_y$, even for pairs outside the graph. For each $x$ choose $y\perp x$ by flipping an octad **containing** its distinguished position while keeping that position. This changes signs on coordinates carrying half the squared length. The spin matrices commute, and $(T_x^{-1}T_y)^2$ has eigenvalues $1/49,49,1$ on the oscillator directions $x,y,\langle x,y\rangle^\perp$, respectively, tensored with $S$. Thus $Q$ commutes with $P_x\otimes I$ for every $x$.

On each $x\otimes S$, write $Q(x\otimes s)=x\otimes Q_xs$. Projecting onto a nonperpendicular line gives $Q_x=Q_y$. Connectivity and $\mathbb E P_x=I/24$ now give $Q=I\otimes Q_*$ on all of $W$. Consequently $Q_*$ commutes with every $g_xg_y$.

The labels $2x-2y$ span $L/2\Lambda=b^\perp$ in $\Lambda/2\Lambda$. Here is a direct verification. In the [neighbor lattice coordinates](FollowTheTurn.md#the-49152-ordinary-lines), changing the distinguished position with the same word gives all signed root pairs $\pm\alpha_i\pm\alpha_j$, since the signs project onto any two positions. Flipping an octad away from the distinguished position starting with the zero word gives its half-root sum. The octads generate the code, also immediate from connectivity of our graph by looking at the changes of word. Hence in $L$ one can subtract such half-root sums to reduce to integral root coordinates. Their sum must be even, since $L$ is cut out in the neighbor by integral pairing with $\sum_i\alpha_i/4$. The signed root pairs generate all such vectors. This proves the assertion even before reducing modulo two.

The spin matrices form a basis of $\operatorname{End}(S)$ with distinct conjugation characters, by unimodularity and $4096^2=2^{24}$. Only labels in $(b^\perp)^\perp=\langle b\rangle$ commute with all the differences. Thus $Q_*=rI+s\gamma_b$. Since $g_x$ anticommutes with the symmetric involution $\gamma_b$, the product $g_x\gamma_b$ is skew-symmetric. Symmetry of $D_x$ forces $s=0$. Finally (3) with $J=I$ forces $r^2=1$.

In fact, equality in the single weighted inequality after summation forces $D_x=rT_x$. Equality of either weighted sum to its nonzero reference value $4096\cdot112$ fixes $r^2=1$. These two numerical comparisons suffice in place of all the individual instances of (1), provided the grading, symmetry and common action hypotheses still hold.

This fixes all the products of $A$ with $W$ up to one sign. Invariance gives the same sign on products of $B$ with $C$. As in the [rotation application](MixedRigidity.md#4-what-this-buys-for-the-rotation), the sign can be corrected by reversing one letter.

## 5. Why the second traces alone fail

There is a matching negative result **on the same real graded vector space**, if one imposes only the trace tests through order two and the common products. Choose just one of the 49,152 lines in $A$. In the mixed trilinear form $(ab,c)$ reverse the sign for that line, extending by linearity and symmetry, leaving every other component of the cubic unchanged. This still defines a commutative metrized algebra with the same grading, identity and specified products.

Every second trace is unchanged. Traces between different letters vanish by the grading. For a fixed letter the unknown contribution to the trace form is twice the contraction of two copies of the mixed tensor over the other two letters. On $B$ and $C$ the altered signs therefore cancel. On $A$ the form was diagonal in the momentum lines, since the spin matrices for distinct lines are orthogonal in the trace inner product. Indeed two distinct norm-four lines have distinct labels modulo $2\Lambda$. Otherwise the two half-sum and half-difference vectors would be nonzero lattice vectors with squared lengths totaling four, contrary to minimum squared length four. Products on $U$ are unchanged, and first traces agree by the grading.

The new tensor is neither common sign choice. Every incident edge of (2) detects the alteration by changing $112\cdot4096$ to its negative. Thus **three is the least trace order that suffices** for this determination with fixed input data. The modified product is a control for the low trace identities. It is not asserted to come from a vertex operator algebra.

## Scope and checks

Only third traces of the form (1) enter, including the instances with the unit. No trace with one input from each of the three moving letters is used. The proof presupposes the positive real form, graded table and Leech actions from the shorter argument. When the comparator is a pullback by a cycle, (1) follows from the global third trace formula on the reference, since the two $A$ arguments move to another letter and the specified products match. It neither recovers those data for an arbitrary theory nor lifts a weight-two isomorphism to the vertex algebra.

Run `python3 -B Classical/Notes/check_third_trace.py` from the repository root. The [script](check_third_trace.py) checks the moments, Fourier blocks and strict inequality in exact arithmetic on the code from [the frame calculation](check_triality.py). The proof of the bounds above uses only the stated code properties.

[Licenses and attribution](../../LICENSING.md)
