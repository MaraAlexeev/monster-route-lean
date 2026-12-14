# A degree-11,000 bound on the leading equations

Classical argument for review, 13 December 2026

Assume the positive primary multiplication table of [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md), with its mixed trace laws through four and the repeated-input fifth. Use unscaled primary multiplication $*$, slices $F_a$, cubic $f$, dimension $N=196883$, and $A=13858/3$. Write $K=\sum_i F_i\otimes F_i$ for an orthonormal basis. The [sharp primary bound](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#3-one-nonnegative-polynomial) is $M=92/\sqrt{564}$.

**Result.** In the complex polynomial ring on the primary space, the leading homogeneous parts of the four equations below generate **every homogeneous form of degree 11,000**. Thus in the affine system every polynomial can be reduced to degree at most 10,999. These conclusions hold without knowing a single solution. In particular, a reduction of representatives does not imply a proof of existence or the same bound for deriving arbitrary affine relations.

## The two interpolations

The unknown is $v=48e-\omega$ for an Ising axis. Put $V=F_v$. Use the two equations
$$
(v,v)=564,\qquad v*v=92v.
$$
As in the parallel locus calculation, insert $V$ into the three slots of $f$ using the two polynomials
$$
\begin{aligned}
p(a,b,c)&=abc-\tfrac34\sum a^2+\tfrac72\sum_{i<j}a_i a_j+7\sum a+17,\\
q(a,b,c)&=\sum_{i\ne j}a_i^2a_j-258-150\sum a+\tfrac{23}2\sum a^2-61\sum_{i<j}a_i a_j .
\end{aligned}
$$
Here $(a_1,a_2,a_3)=(a,b,c)$. The two equations are
$$
\begin{aligned}
p(V_1,V_2,V_3)f
 &=\sum_{\mathrm{cyc}}(v,-)\bigl(\tfrac{14}3 V^2-\tfrac{73}{12}V-\tfrac{22}3 I\bigr)+\tfrac{350}9 v^{\otimes3},\\
q(V_1,V_2,V_3)f
 &=\sum_{\mathrm{cyc}}(v,-)\bigl(\tfrac{50}3 V^2+\tfrac{311}2V-\tfrac{44}3 I\bigr)+\tfrac{448}3 v^{\otimes3}.
\end{aligned}
$$
A matrix on the right acts as a symmetric bilinear form on the remaining two slots. These equations are necessary on every real axis. To see this, use the spectrum and fusion calculation in SharpSign. On the transverse slots the only possibly nonzero unordered triples are $(-2,-2,-2),(-2,1,1),(-2,22,22),(22,1,1)$, and both polynomials vanish there. With one $v$ slot and equal transverse eigenvalues $r$, one needs $r p(92,r,r)/564$ and $r q(92,r,r)/564$, which are exactly the displayed quadratics at $r=-2,1,22$. With three $v$ slots the remaining coefficients are $350/9$ and $448/3$. All other triples vanish by invariance. Thus these identities need no transfer of formal moments to actual axes.

## A hypothetical surviving tensor

Let $m=11000$. If the leading forms fail to generate the full space in degree $m$, take a real unit symmetric tensor $h$ perpendicular to their products by arbitrary homogeneous forms of complementary degree. This is possible over the reals since all generators have real coefficients. In any two slots of $h$ the metric and product contractions vanish. In any three slots of $h$ the two leading cubic operators vanish. In fact, pair against an arbitrary tensor in the other slots and use that $h$ is symmetric.

Define
$$
k=\langle h,K_{12}h\rangle,\quad a=\|K_{12}h\|^2,\quad
 b=\langle K_{12}h,K_{13}h\rangle,\quad
 d=\langle K_{12}h,K_{34}h\rangle.
$$
The [fourth trace](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/RankIdentity.md#recovering-the-two-traces) on symmetric pairs killed by both contractions gives
$$
k\ge-7/3,\qquad a=\tfrac{148}3k+\tfrac{1085}9.
$$
The leading part of $q$ gives
$$
6b=50k+448/3.
$$
Indeed on a pure input $v^{\otimes3}$ the output of $K_{12}$ is the bilinear form $V^2$ in the first two slots and $v$ on the third. Applying $K_{13}$ next gives $f(a,V^2b,Vc)$ on test slots $(a,b,c)$. The six choices of two distinct pairs give all six terms. Likewise the leading part of $p$ says that the contraction against $h$ on both sides of $\sum_{ijk}f_{ijk}F_i\otimes F_j\otimes F_k$ on three slots equals $14k+350/9$.

For each slot $i$ define $B_i=(m-1)^{-1}\sum_{j\ne i}K_{ij}h$. Since $\langle h,B_i\rangle=k$,
$$
 k^2\le \|B_i\|^2=b+\frac{a-b}{m-1}.
$$
At $k=11$ the left side is strictly larger than the right and grows faster thereafter, hence $k<11$. Moreover
$$
\left\|\frac1m\sum_i B_i\right\|^2
=\frac{a+2(m-2)b+\binom{m-2}{2}d}{\binom m2}
\le\|B_1\|^2.
$$
Consequently $d\le b+(a-b)/(m-3)$.

## A vector test

Put $X_i=\sum_{a=1}^m F_i^{(a)}$, where the superscript specifies a slot, and $m_j=m(m-1)\cdots(m-j+1)$. For a symmetric tensor $L$ write $L(g)=L(g,\ldots,g)/\sqrt{m!}$. Take independent complex Gaussian coordinates of density $e^{-|w|^2}/\pi$ for $g$. Use
$$
 z=g*\bar g,\qquad Y_i(g)=(X_i h)(g).
$$
The first vector is real. The second is chosen so the cubic relation acts on three slots while the squared norm test uses just two. Set
$$
 U=\mathbb E\|Y(g)\|^2,\qquad V=\mathbb E\langle Y(g),F_zY(g)\rangle,\qquad
 W_0=\mathbb E\|z\|^2\|Y(g)\|^2.
$$
The inner product here is Hermitian. The [slice bound](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md#2-the-variance-on-the-negative-space) and Cauchy–Schwarz give $V^2\le M^2 U W_0$.

For symmetric tensors $L,D$ the Gaussian integrals needed are
$$
\begin{aligned}
\mathbb E\,\overline{L(g)}D(g)&=\langle L,D\rangle,\\
\mathbb E\,\overline{L(g)}D(g)\,z_i&=\langle L,X_i D\rangle,\\
\mathbb E\,\overline{L(g)}D(g)\,\|z\|^2
 &=m_2\langle L,K_{12}D\rangle+A(2m+N)\langle L,D\rangle .
\end{aligned}
$$
Indeed expectation sums matchings of holomorphic to antiholomorphic slots since the one-coordinate integral of $w^a\bar w^b$ equals $\delta_{ab}a!$. Without internal matches in the extra pairs, each copy of $F_i$ acts on a distinct slot. A single internal match in $z_i$ gives zero by the first trace. In $\|z\|^2$ a single cross match can be made in two ways and inserts $\sum_i F_i^2=A I$ in one slot. The double cross match gives $AN$.

Consequently
$$
\begin{aligned}
U&=\sum_i\|X_i h\|^2=mA+m_2 k,\\
V&=\sum_{ijl}f_{ijl}\langle h,X_i X_j X_l h\rangle\\
 &=899mA+2697m_2 k+m_3(14k+350/9).
\end{aligned}
$$
For $V$, three distinct slots give the leading $p$ identity. With two coincident slots use $\sum_{ij} f_{ijl} F_i F_j=899 F_l$ by the third trace. Three coincident slots give $899 A I$.


Finally
$$
W_0=A(2m+N)U+m_2\sum_i\langle X_i h,K_{12}X_i h\rangle .
$$
In the last sum, two slots outside $\{1,2\}$ give $(m-2)Ak+(m-2)(m-3)d$ together, according as they coincide or differ. Exactly one inside gives $4(m-2)b$ by moving the outside operator through $K_{12}$. For both inside use $K_{12}\le A I$, which follows by summing $(F_i^{(1)}-F_i^{(2)})^2\ge0$. Their joint contribution is at most
$$
 A\sum_i\|(F_i^{(1)}+F_i^{(2)})h\|^2=2A(A+k).
$$
Hence
$$
 W_0\le W=A(2m+N)U+
 m_2\big[(m-2)(Ak+mb+a)+2A(A+k)\big].
$$

## The contradiction

Since $U\ge0$, we have $-A/(m-1)\le k<11$. At $m=11000$ the quadratic $(V^2-M^2 U W)/m^6$ is strictly concave with quadratic coefficient less than $-53$. Its endpoint values exceed $1084$ and $1064$, respectively. This contradicts the slice bound throughout the interval. The [rational check](ystar.py) and [interpolation check](tcheck.py) use only the Python standard library.

The [homogenization argument](Torsion.md) now gives the exact solution count for these four families of equations in degree **22,000**. The norm and primary square equations, together with the first tensor equation, characterize the axes by [the cubic calculation](../Commutators/AxisCubic.md). Every axis also satisfies the other tensor equation. Adding necessary equations preserves the reduced affine scheme here because the original affine ideal is already radical and contains every polynomial vanishing on that finite set.
