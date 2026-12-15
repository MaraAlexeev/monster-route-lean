# A sharp bound of 196,883 from positivity at central charge 24

*Classical proof proposal · 15 December 2026 · AI-generated draft for independent review*

## Abstract

How large can the first nontrivial space of states be? In a positive real vertex operator algebra of central charge 24 with no weight-one states, we obtain a bound of 196,883 on the dimension of the weight-two primary space. The proof constructs orthonormal vectors, one per basis element, with a common vacuum coordinate. At equality we deduce the four ordered trace identities for multiplication on weight two. The argument uses modes through weight six. It assumes no modularity, rationality, generation or symmetry group. Moonshine attains the bound. Whether equality forces the Monster remains open.

## 1. The bound

Let $V$ be a vertex operator algebra of CFT type over the reals with positive definite invariant form, vacuum $\mathbf1$ of norm one, conformal vector $\omega$, central charge $24$ and $V_1=0$. Equivalently one may work on the specified real form of a complex algebra. Write

$$
 V_2=\mathbb R\omega\oplus P,\qquad P=\omega^\perp\cap V_2,\qquad d=\dim P .
$$

Here $P$ consists of Virasoro primaries. Indeed $L(1)V_2=0$ and $L(2)$ pairs with $\omega$. We have $\|\omega\|^2=12$. Use $Y(a,z)=\sum_k a_{(k)}z^{-k-1}$ and $ab=a_{(1)}b$ on $V_2$. The product is commutative with unit $\omega/2$ and invariant inner product.

**Theorem 1.** We have $d\le D=196883$. At equality the four laws in §4 hold on $V_2$.

Here is the geometry of the bound. Take an orthonormal basis $p_1,\ldots,p_d$ of $P$. For a real matrix $H$ form the state

$$
 C_n(H)=\sum_{ij} H_{ij}(p_i)_{(3-n)}p_j
$$

and let $B_n(H)$ be its orthogonal projection onto the weight-$n$ Virasoro primaries. In particular $C_0(H)=(\operatorname{tr}H)\mathbf1$. All matrix norms below are Hilbert–Schmidt norms on ordered pairs.

**Theorem 2.** For every symmetric $H$,

$$
 \frac{(\operatorname{tr}H)^2}{196883}
 +\frac{3\|B_2(H)\|^2}{13858}
 +\frac{\|B_4(H)\|^2}{54}
 +\frac{\|B_6(H)\|^2}{4}
 =\|H\|^2. \tag{1}
$$

For every skew-symmetric $H$,

$$
 \frac{\|B_3(H)\|^2}{564}+\frac{\|B_5(H)\|^2}{4}=\|H\|^2. \tag{2}
$$

Think of (1) as a linear isometry into four orthogonal spaces. The images of the diagonal matrix units $E_{ii}$ are orthonormal and each has vacuum coordinate $1/\sqrt D$. Bessel's inequality gives $d/D\le1$. Equivalently, at the identity matrix $I_P$,

$$
 d\left(1-\frac dD\right)=
 \frac{3\|B_2(I_P)\|^2}{13858}
 +\frac{\|B_4(I_P)\|^2}{54}
 +\frac{\|B_6(I_P)\|^2}{4}. \tag{3}
$$

At equality all three vectors vanish. This is where a dimension count begins to constrain the multiplication. The additional direction in $196884=196883+1$ is the conformal vector common to every such theory.

![A three-vector model of the common vacuum coordinate and its orthogonal projections](figures/vacuum.svg)

*The equality case in three dimensions.* After subtracting the common vertical component, three vectors form a centered equilateral triangle. In general, subtracting the vacuum component leaves vectors with Gram matrix $(\delta_{ij}-1/D)_{ij}$. At $d=D$ they form a centered regular simplex. Every orthonormal basis gives such a simplex, so this construction alone cannot select a distinguished basis.

## 2. Cancelling the products

First compute before projecting. On $V_2$ write $L_a b=ab$, and on $P$ put $F_a=\operatorname{pr}_P L_a|_P$. For $a,b\in P$ we have $ab=F_a b+(a,b)\omega/6$. Define

$$
 m(H)=B_2(H),\qquad K(H)=\sum_i F_{p_i}H F_{p_i}.
$$

Total symmetry of $(ab,c)$ gives $m^*x=F_x$. The operator $K$ is self-adjoint and commutes with transposition.

For $a,b,c,e\in P$ and $3\le n\le6$, adjunction and the mode commutator give

$$
\begin{aligned}
 (a_{(3-n)}b,c_{(3-n)}e)
 &= (ab,ce)-(ae,bc)+(n-2)(ac,be)\\
 &\quad+\binom{n-1}{3}(a,c)(b,e)
      +\delta_{n,4}(a,e)(b,c).
\end{aligned} \tag{4}
$$

Indeed $a_{(3-n)}^*=a_{(n-1)}$. Commute this mode past $c_{(3-n)}$. The zeroth product contributes $(a_{(0)}c)_{(2)}=[L_a,L_c]-L_{ac}$, and the first contributes $(n-1)L_{ac}$. The second vanishes since $V_1=0$, and the third is the vacuum term. The reversed product survives only at $n=4$.

Write $Q=(H,KH)+\|H\|^2/3$, the contraction of $(ac,be)$ against two copies of $H$. For symmetric $H$ the contraction of $(ae,bc)$ is also $Q$, and for skew $H$ it is $-Q$. Hence on symmetric matrices

$$
\begin{aligned}
 \|C_2\|^2&=\|m(H)\|^2+(\operatorname{tr}H)^2/3,\\
 \|C_4\|^2&=\|C_2\|^2+Q+2\|H\|^2,\\
 \|C_6\|^2&=\|C_2\|^2+3Q+10\|H\|^2 .
\end{aligned}
$$

The coefficients $1,-3,2$ cancel both unknown product terms. On skew matrices $\|C_3\|^2=2Q$ and $\|C_5\|^2=4Q+4\|H\|^2$. We obtain

$$
\begin{aligned}
 \|C_6\|^2-3\|C_4\|^2+2\|C_2\|^2&=4\|H\|^2 &&(H^t=H),\\
 \|C_5\|^2-2\|C_3\|^2&=4\|H\|^2 &&(H^t=-H).
\end{aligned} \tag{5}
$$

The minus signs make positivity hard to see. Separating the Virasoro descendants resolves this.

## 3. Where the number comes from

For $k>0$ the primary mode commutator gives

$$
 L(k) C_n(H)=(n+k-2) C_{n-k}(H).
$$

Skew symmetry modulo $L(-1)V_{n-1}$ gives $B_n(H^t)=(-1)^n B_n(H)$. At each weight the complement of all descendants consists exactly of primaries by adjunction. Descendants of orthogonal highest vectors are mutually orthogonal, by commuting positive modes to the right.

Fix a unit primary $u$ of weight $h$ and take decreasing partitions $s$ of $n-h$ (allow repetitions, omit parts 1 for the vacuum). Let $G$ be the Gram matrix of $L(-s_1)\cdots L(-s_r)u$. The pairings with $C_n$ equal $(u,B_h)$ times the vector

$$
 v_s=\prod_{i=1}^r\left(n-\sum_{j<i}s_j+s_i-2\right).
$$

Consequently $\|C_n\|^2=\sum_h g_{nh}\|B_h\|^2$ with $g_{nh}=v^tG^{-1}v$. The diagonal coefficients are 1. The other entries needed in (5) are

| $n$ | $h=0$ | $h=2$ | $h=3$ | $h=4$ |
|---|---|---|---|---|
| 2 | $1/3$ | | | |
| 4 | $76/213$ | $49/41$ | | |
| 6 | $238490/590649$ | $10991/6929$ | | $83/27$ |
| 5 | | | $283/141$ | |

For example at $(n,h)=(4,0)$ the basis partitions are $(4),(2,2)$, the vector is $(6,8)$ and the Gram matrix has rows $(120,72)$ and $(72,384)$. All entries follow from

$$
 [L(i),L(j)]=(i-j)L(i+j)+2(i^3-i)\delta_{i,-j}.
$$

The [rational calculation](../Calculations/Extremal/capacity.py) prints the matrices and checks positive pivots. In particular the coefficient of $(\operatorname{tr}H)^2$ in the first line of (5) is

$$
 \frac{238490}{590649}-3\frac{76}{213}+\frac23=\frac4{196883}.
$$

The other coefficients there are $6/6929,2/27,1$. In the second line they are $283/141-2=1/141$ and 1. Dividing by four proves Theorem 2.

## 4. Equality forces the ordered trace laws

For primary inputs write $T(a,\ldots,e)=\operatorname{tr}_{V_2}(L_a\cdots L_e)$. The claimed formulas are

$$
\begin{aligned}
 T(a)&=0,\\
 T(a,b)&=4620(a,b),\\
 T(a,b,c)&=900(ab,c),\\
 T(a,b,c,e)&=166[(ab,ce)+(ae,bc)]-116(ac,be)\\
 &\quad+52[(a,b)(c,e)+(a,c)(b,e)+(a,e)(b,c)].
\end{aligned} \tag{6}
$$

The fourth formula distinguishes the order of the inputs. Evaluating only on repeated inputs would lose information.

**First three traces.** Let $I$ denote the identity operator on matrices, $J(H)=(\operatorname{tr}H)I_P$ and $M=m^*m$. From §§2–3 on symmetric matrices we have

$$
 U=B_4^*B_4=K+\tfrac73 I-\tfrac8{41}M-\tfrac5{213}J .
$$

Suppose $d=D$. By (3), $m(I_P)=0$ and $U(I_P)=0$. Hence $\operatorname{tr}F_x=0$ and

$$
 K(I_P)=\left(\tfrac{5d}{213}-\tfrac73\right) I_P=A I_P,\qquad A=13858/3 .
$$

By total symmetry $K(I_P)=mm^*$, so $\operatorname{tr}(F_x F_y)=A(x,y)$. Apply (1) to $H=m^*x$. The term $\|m(H)\|^2/A$ alone equals $\|H\|^2$. Thus $U(F_x)=0$ and

$$
 K(F_x)=\left(\tfrac8{41}A-\tfrac73\right)F_x=b_0 F_x,\qquad b_0=899.
$$

Pairing this with $y\otimes z$ gives $\operatorname{tr}(F_xF_yF_z)=b_0(xy,z)$.

**Two bounded operators.** On skew matrices define $R=K+I/3$. On the symmetric complement $W=(\mathbb R I_P\oplus\operatorname{im}m^*)^\perp$ within the symmetric matrices define $G=K+7I/3$. The preceding eigenvalue equations imply invariance. Since $B_3^*B_3=2R$ on skew matrices and $U=G$ on $W$, (1) and (2) give

$$
 0\le R\le282 I,\qquad 0\le G\le54 I .
$$

Write $\tau$ for transposition. On the whole tensor square,

$$
 \operatorname{tr}K=0,\quad \operatorname{tr}(\tau K)=dA,\quad
 \operatorname{tr}K^2=dA^2,\quad \operatorname{tr}(\tau K^2)=dAb_0 .
$$

Indeed $K=\sum_i F_{p_i}\otimes F_{p_i}$ and the last contraction is $\sum_i(F_{p_i},K(F_{p_i}))$. Project with $(I\pm\tau)/2$ and remove the known symmetric blocks of eigenvalues $A,b_0$ and dimensions $1,d$. Before shifting the resulting figures are

| Space | Dimension | Trace of $K$ | Trace of $K^2$ |
|---|---|---|---|
| Skew | $d(d-1)/2$ | $-dA/2$ | $dA(A-b_0)/2$ |
| $W$ | $d(d-1)/2-1$ | $dA/2-A-db_0$ | $dA(A+b_0)/2-A^2-db_0^2$ |

After shifting,

$$
\begin{aligned}
 \operatorname{tr}R^2&=282\operatorname{tr}R=282^2\cdot21296876,\\
 \operatorname{tr}G^2&=54\operatorname{tr}G=54^2\cdot842609326.
\end{aligned}
$$

Every eigenvalue contributes a nonnegative quantity to the trace of $R(282I-R)$ or $G(54I-G)$. Both traces vanish. Thus only the endpoints occur. In particular the images of the pair maps $B_3,B_4$ have dimensions $21296876,842609326$ respectively, without a preliminary count of higher states.

**The ordered fourth trace.** Checking on the four invariant summands gives

$$
 K^2=(\tfrac{496}3 I-116\tau)K+\tfrac{965}9 I+\tfrac{40}3\tau
       +\tfrac{496}3 M+\tfrac{965}9 J.
$$

Between $a\otimes e$ and $b\otimes c$ the left side equals $\operatorname{tr}(F_aF_bF_cF_e)$ by total symmetry. To pass to the full operators use

$$
 L_x=\begin{pmatrix}0&x^t/\sqrt3\\ x/\sqrt3&F_x\end{pmatrix}
 \quad\text{on }\mathbb R(\omega/\sqrt{12})\oplus P .
$$

At length four the additional terms are $2[(F_a b,F_c e)+(F_a e,F_b c)]/3$ and $[(a,b)(c,e)+(a,e)(b,c)]/9$. These give (6). This completes Theorem 1.

## 5. What this explains and what it leaves open

**A finite test.** On a Euclidean space $P$ of dimension $D$, start with any symmetric cubic, define $m,M,K,J,U,R$ as above and restore the one-dimensional unit block. The four laws (6) are equivalent to the following inequalities on symmetric and skew matrices respectively,

$$
 0\le U\le54(I-J/D-M/A),\qquad 0\le R\le282I.
$$

Indeed these bounds suffice for every equality argument in §4. In reverse, (6) gives the four blocks of $K$ by the same tensor contraction, hence the inequalities. For example the zero cubic already fails the first test since $U(I_P)=-A I_P$. These finite tests do not construct a vertex algebra. If the first three trace laws are already given, [a third-moment argument](../Calculations/Extremal/Cubic.md) shows that the two lower bounds alone force the fourth law.

**Other central charges.** For $1<c\le24$ the same symmetric calculation gives an upper bound

$$
 d\le \frac{(2c-1)(5c+22)(7c+68)}{2(c^2-55c+748)} .
$$

In the calculation leading to (5) the scalar contribution to $Q$ changes to $8\|H\|^2/c$ and still cancels. Replacing 2 in the central term of §3 by $c/12$ gives the following coefficients of $\|B_h\|^2$ before division by four,

$$
\begin{aligned}
 h=0 &: \quad \frac{8(c^2-55c+748)}{(2c-1)(5c+22)(7c+68)},\\
 h=2 &: \quad \frac{c(5c^2-572c+11220)}{2(c+15)(5c+44)(35c-34)},\\
 h=4 &: \quad \frac{2(40-c)}{9(c+24)},\qquad h=6 :\quad 1 .
\end{aligned}
$$

All are positive in this range. The [symbolic calculation](../Calculations/Extremal/charge.py) gives the Gram determinants as well. Each is a product of positive factors in this range. Setting $H=I_P$ proves the bound for $d>0$, and the zero case is immediate.

**Equality and prior work.** The expression for the dimension is familiar. [Tuite and Van, §6, case $\ell=2$](https://arxiv.org/pdf/1401.5229#page=20) obtain it for exceptional vertex operator algebras. Their input includes the condition that $C_6(I_P)$ be a Virasoro vacuum descendant. Here a dimension bound precedes that condition. At equality the condition follows from (3) and the decomposition in §3. At charge 24 the [technical addendum](../Calculations/Extremal/Equality.md) uses their character equation to recover the character $j-744$ and generation by $V_2$. It also gives an exact test for the vanishing of primary traces on $V_2$ through weight 11 and failure at 12. Compare [Höhn, Theorem 4.2](https://arxiv.org/pdf/math/0701626#page=16) for the direction starting with a conformal design.

The Moonshine example realizes equality and its trace laws are classical. See [Matsuo, §§3–4 and Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16). The point of the argument here is to deduce the bound and the four laws from local positivity and equality, without an assumption on automorphisms. No priority claim is intended.

A common character and four common trace laws still allow the logical possibility of different products. The [two-energy argument](TwoEnergies.md) would give an involution if some decomposition has exactly two interior energies. Whether equality forces such a decomposition remains open. For the other approaches and the tests that failed, see the [research notes](../Calculations/Extremal/README.md).

**Follow-up.** [Four Casimirs](FourModes.md) derives regularity and holomorphicity directly at equality. [The projective construction](Quadrics.md) recovers the weight-two algebra from the geometry of squares in the resulting finite quotient.

[Licenses and reuse](../../LICENSING.md)
