# How far apart would two Moonshine geometries have to be?

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

Suppose two theories at the weight-two bound give different multiplication tables up to isometry. Even after any complex linear change of variables their spaces of quadrics must differ by at least 651 dimensions on each side. The argument starts with real isometries, then treats unitary changes and finally changes of metric. It gives a sufficient criterion for equality. We do not know how to produce the required overlap.

## Statement and hypotheses

The geometric inputs are [Quadrics §§3–5](Quadrics.md). The only previous distance estimate needed is [ApproximateSign](../AxisMoments/ApproximateSign.md), for two distinct tables. Rational checks are in [the accompanying script](../Calculations/Extremal/separation.py).

Let $f,g$ be two real positive equality cases, or two primary cubics satisfying the four mixed laws and the bound $\|F_x\|_{\mathrm{op}}\le4$ on unit slices. For positive equality VOAs this last bound follows also from the minimum nonzero unitary Virasoro central charge $1/2$. Below $1/2$ the [level-six vacuum determinant](Positivity.md) is negative for positive charge. Indeed at a maximum $m>0$ of the full unit cubic a maximizing vector $x$ satisfies $x^2=mx$, so $2x/m$ is a Virasoro vector of charge $8/m^2$. To pass to slices maximize $L=\|x^2\|$ on the unit sphere. Then $x(x^2)=L^2x$, so $y=x^2/L$ satisfies $xy=Lx$. Norton gives $L^2\le(x^2,y^2)\le Lm$, and Rayleigh quotients give the slice bound.

**Conclusion.** If the two cubics are inequivalent under orthogonal maps, the full complex systems $\mathcal S_f,\mathcal S_g$ of $s=842806210$ quadrics from Quadrics satisfy

$$
 \dim(g_0\mathcal S_f g_0^t\cap\mathcal S_g)\le s-651
 \qquad(g_0\in GL_{196884}(\mathbb C)).
$$

In particular a common subsystem after deleting at most 650 dimensions on each side forces isometry. No input line or metric has to be marked. This tests existence of an isometry, without asserting that the given partial match extends. For unitary congruences in the balanced coordinates the sum of squared sines of principal angles exceeds **9,000**.

Write $d=196883$, $A=13858/3$, $r=842609326$. Use Hilbert–Schmidt norms, complexifications and orthogonal projectors. For equal-dimensional subspaces write

$$
 D(E,E')=\tfrac12\|P_E-P_{E'}\|^2=\|(1-P_{E'})P_E\|^2.
$$

Thus $D$ is bounded by the codimension of the intersection. Use $P$ for the slice space with orthonormal basis $S_i=F_i/\sqrt A$. It acts as a projector when appropriate.

## 1. Real orthogonal comparison and crossing

For any real orthogonal alignment, $D(P_f,P_g)>64$. Here are the details to make the previous input precise. Choose the sign giving nonnegative cubic overlap, write $M=d-\langle f,g\rangle/A$, and $C_{ij}=\langle S_i^f,S_j^g\rangle$. ApproximateSign gives $M>60$ for every alignment of inequivalent cubics. Put $a=1-M/d$ and $C_0=C-aI$. For traceless $X$ acting on one slot of $g/\sqrt A$, symmetrization has squared norm

$$
 (\|X\|^2+2\langle X,K_g(X^t)\rangle/A)/3\le q\|X\|^2,
 \quad q=(1+1798/A)/3 .
$$

This follows by swapping slots and using the spectrum in Quadrics. Pairing at $X=C_0$ with $(f-ag)/\sqrt A$ gives $\|C_0\|^2\le qd(1-a^2)$. Thus $D=d-\|C\|^2\ge (1-q)M(2-M/d)>64$. This is the two-table form of StateCheck §7.

There is also an exact simultaneous relation. Let $G,Q$ project onto $\mathcal G,\mathcal L$, and let $\Delta$ denote differences under any real orthogonal alignment. Set $c=899+7/3$ and

$$
 t=\langle\Delta P,\Delta K\rangle/\|\Delta P\|^2.
$$

Then

$$
 \frac{D(G_f,G_g)}{D(P_f,P_g)}
 =\frac{A^2/2+c^2+(A/2-2c)t}{54^2}\in(4080,4100),
 \qquad
 \frac{D(Q_f,Q_g)}{D(P_f,P_g)}
 =\frac{A(A-t)}{2\cdot282^2}\in(107,110).
$$

Indeed $\Delta K$ is a crossing of $A\Delta P$ by permutation of four ordered indices, and $\Delta K_{\mathrm{sym}}=c\Delta P+54\Delta G$, $\Delta K_{\mathrm{skew}}=282\Delta Q$. Projection onto the other system’s $G$ uses only the component perpendicular to that system’s slices, so $-\|\Delta P\|^2\le\langle\Delta P,\Delta G\rangle\le0$. Thus $c-54\le t\le c$. The squared norms of the symmetric and skew pieces are $(A^2\pm At)\|\Delta P\|^2/2$, since the inner product of any two distinct pairings of $A\Delta P$ is the same by its pair symmetries. Subtract $c\Delta P$ from the symmetric piece to obtain the formulas. For example, over **real orthogonal** changes on the primary space the primary quadratic systems alone lose more than 261,120 dimensions.

## 2. An arbitrary unitary alignment of the slices

For every unitary $V$ on the primary space,

$$
 p=D(\operatorname{Ad}_V P_f,P_g)>9,\qquad \operatorname{Ad}_V X=VXV^* .
$$

Suppose $p\le9$. Put $W=V^tV$, $w=\operatorname{tr}(W)/d$. The skew parts of $VS_iV^*$ cost at most $p$ in total squared norm, hence

$$
 4p\ge\sum_i\|[W,S_i]\|^2\ge 2(1-899/A)d(1-|w|^2)>1.6d(1-|w|^2)
$$

with the final strict sign replaced by equality if $|w|=1$. The first step follows by subtracting transposes, the second by expanding the commutators and removing the scalar part. Hence $|w|>.99$. Adjust the phase to make $w$ real positive. The real and imaginary parts of symmetric unitary $W$ commute and diagonalize in a real orthogonal basis. Take the symmetric unitary square root $B$ with eigenvalues in the closed right half-plane. Then $V=OB$ with $O$ real orthogonal and

$$
 \|B-I\|^2\le\tfrac12\|W-I\|^2
 =d(1-|w|)\le 2.5p/1.99 .
$$

The least symmetric eigenvalue of $K$ is $-7/3$, so

$$
 D(\operatorname{Ad}_V P_f,\operatorname{Ad}_O P_f)
 \le \sum_i\|[B-I,S_i]\|^2\le2.01\|B-I\|^2\le1.6^2p .
$$

The triangle inequality for $\sqrt D$ contradicts §1 since $2.6^2\cdot9<64$.

## 3. Unitary comparison without a marked stress line

Write $X_z=(ez^t+ze^t)/\sqrt2$ with $e$ the balanced first coordinate, and embed the slices in the lower block. For the operator $\Phi_{\mathcal S}$ of Quadrics the upper eigenvalue in the mixed two-by-two block has eigenspace

$$
 J_z=aS_z+bX_z,\qquad a^2+b^2=1,\quad a^2>.999 .
$$

Indeed the diagonal gap exceeds $47-.024$ and the normalized off-diagonal entry is $v\beta\sqrt{2A}$ in the notation there. Its separation from all other eigenvalues exceeds 43. This operator is an isometric rearrangement of the full orthogonal projector on ordered matrix entries. Thus for any unitary $U$ on the full space,

$$
 D(\operatorname{Ad}_U J_f,J_g)\le D(U\mathcal S_f U^t,\mathcal S_g)/43^2 .
$$

In the two eigenbases expand the squared difference of operators as the sum of squared eigenvalue differences times squared eigenvector overlaps. Both directions across the separated block occur, cancelling the two factors of two.

Put $L=J_g^*\operatorname{Ad}_U J_f$ using isometries from the primary space. This is a contraction. Choose a unit primary vector $h$ in the direction of the lower part of $Ue$, arbitrary when that part vanishes. Write $T$ for the projection onto $h^\perp$ within the primary space. The lower block $C$ of $U$ has $TCC^*T=T$, so $TC=TV$ for a unitary $V$ on the primary space by completion of rows. Compressing the residual $\operatorname{Ad}_U J_f-J_g L$ on both sides to $T$ kills all cross terms involving $e$ or $Ue$. Consequently

$$
 \sum_i\|T(VS_i^fV^*-S^g_{L e_i})T\|^2\le
 D(\operatorname{Ad}_U J_f,J_g)/a^2 .
$$

Complete the lost row by either phase $\pm1$ on $h$, multiplying $V$ on the left. On the two off-diagonal strips the squared error averaged over the signs is the sum of the separate energies, at most four. Indeed each family has total energy at most one on any unit row and any unit column by $\sum S_i^2=I$ and contractivity of $L$. In the remaining $h,h$ corner each family's squared norm is at most $16/A$. For a complex unit $u=x+iy$ the entries $u^* F_i u$ are the real sums $x^t F_i x+y^t F_i y$, whose vector norm is at most four by the real slice bound. This also applies after the contraction $L$. For the better sign the full error therefore gives

$$
 9<p\le D(U\mathcal S_f U^t,\mathcal S_g)/(.999\cdot43^2)+4+64/A .
$$

The quantity $p$ here refers to the completed unitary on the primary space in §2. This proves the claimed unitary gap.

## 4. Uniform lower bound for the change of metric

For traceless Hermitian $H$ put $\rho(H)Y=HY+YH^t$ and $Q_0=P_{\mathcal S}$. We claim

$$
 \|(I-Q_0)\rho(H)Q_0\|^2\ge2800\|H\|^2.
$$

First take traceless Hermitian $Z$ on the primary space alone. The lower system $\mathcal G$ has slice eigenvalue greater than 47 for $\Phi_{\mathcal G}$, with all other eigenvalues at distance greater than 43 by Quadrics §5. Differentiate the separated-eigenspace estimate in §3 at $\exp(itZ)$ and use the off-diagonal projector derivative. This gives

$$
 \|(I-G)\rho(Z)G\|^2\ge43^2\|(I-P)\operatorname{ad}_Z P\|^2
 \ge43^2(2-1798/A-4(845/(3A))^2)\|Z\|^2.
$$

Indeed the full commutator cost is at least $(2-1798/A)\|Z\|^2$. Its slice coefficients are $\langle S_j,[Z,S_i]\rangle=\pm2 K(Z_{\mathrm{skew}})_{ij}/A$ up to index order, by cyclicity and symmetry, and the skew spectral radius is $845/3$.

Write $H$ in blocks with diagonal entries $k,Z+lI$ and lower column $z$. For inputs in $\mathcal G$ the scalar $l$ contributes inside $\mathcal G$. First keep only outputs in the lower complement of the scalar, slice and $\mathcal G$ blocks. Removing the scalar and slices from the last display costs at most $(4/d+4)\|Z\|^2$ by taking adjoints and using $\sum S_i^2=I$.

Next use the orthogonal outputs $pX_i-q S_i$, where $q=\sqrt{2v}$ and $p=\sqrt{1-2v}$, perpendicular to the normalized system vectors $qX_i+pS_i$. The cross component from $z$ on an orthonormal real basis $Y_j$ of $\mathcal G$ costs $2p^2\sum_j\|Y_j\bar z\|^2=2p^2(r/d)\|z\|^2$. Its interference with the lower slices leaves at least $\tfrac32 p^2(r/d)\|z\|^2-12\|Z\|^2$ by $\|x+y\|^2\ge3\|x\|^2/4-3\|y\|^2$ and the preceding slice bound.

Finally use inputs $qX_i+p S_i$ with outputs $pX_i-qS_i$. The sum of the diagonal coefficients is $dpq(k-l)$. The $Z$ terms sum to zero by tracelessness and $\sum S_i^2=I$, and the $z$ terms sum to zero by $\sum_i S_i e_i=0$. Cauchy gives at least $dp^2q^2(k-l)^2$ in squared norm. Adding the three bounds gives coefficients greater than $2800$, $5600$, and $2800$ on $\|Z\|^2$, $\|z\|^2$, and $(k-l)^2$, respectively, using $\|H\|^2=\|Z\|^2+2\|z\|^2+k^2+dl^2$, $.02<v<.025$, $k+dl=0$ and $(k-l)^2\ge k^2+dl^2$.

## 5. Arbitrary complex congruence

As in [Relations §3](../Calculations/Extremal/Relations.md), use polar decomposition up to scalar, $g_0=Ue^H$. Write $Q_t$ for the projector onto $e^{tH}\mathcal S_f(e^{tH})^t$ and $Y$ for the target projector pulled back by $U$. The superscript on the last exponential here means transpose. Set $X=\rho(H)$, $h=\|H\|$, $B_t=(I-Q_t)XQ_t$, $F(t)=\operatorname{tr}(XQ_t)$, $D_t=\frac12\|Q_t-Y\|^2$. Both endpoints $Q_0,Y$ are balanced, so $F(0)=\operatorname{tr}(XY)=0$. The spectral spread of $X$ is at most $w=2\sqrt2 h$ by Cauchy on the two extreme eigenvalues of $H$. Here $H$ is Hermitian and traceless by removal of the overall scale.

Suppose the final intersection loses $k\le650$ dimensions. Then $D_1\le k$. For a sharper endpoint bound use the positive and negative parts of $Q_1-Y$, each a positive contraction of rank at most $k$ (on the orthogonal complement of the intersection the two projections have rank $k$ each, and a positive spectral subspace of their difference injects into the range of the first). Each has trace $s_0\le k$. For one such contraction take its diagonal $z_{ij}$ in the orthonormal symmetric basis indexed by $i\le j$ in an eigenbasis of $H$. Regard these as edge weights including loops, and let $r_i$ be the sum incident at vertex $i$ counting loops twice. Then

$$
 \sum_i r_i^2\le s_0^2+7s_0.
$$

Indeed two distinct ordinary edges share at most one vertex. The diagonal terms for equal edges cost at most $3\sum z_{ij}^2\le 3s_0$ beyond the baseline $s_0^2$. A loop paired with a distinct incident edge contributes one extra unit of multiplicity, costing at most $4s_0$ over both orders since each ordinary edge meets two possible loops of weight at most one. The two resulting nonnegative row vectors thus have squared distance at most $2k(k+7)$. In these coordinates $X$ has diagonal entries $H_{ii}+H_{jj}$. Hence $F(1)\le h\sqrt{2k(k+7)}$.

We have $Q'_t=B_t+B_t^*$ and $F'=2\|B_t\|^2$. Differentiating $B_t$ and keeping its off-diagonal block gives $X_{22}B_t-B_tX_{11}$, so $(\|B_t\|^2)'\ge-2w\|B_t\|^2$. For $h>0$, integration and §4 give

$$
 h\sqrt{2k(k+7)}\ge F(1)\ge 2800 h^2(1-e^{-2w})/w ,
 \qquad 1-e^{-2w}\le \sqrt{k(k+7)}/700 < 15/16 .
$$

Thus $e^w<4$.

In the moving decomposition by $Q_t$, the two diagonal blocks of $Q_t-Y$ are opposite in sign and each has trace norm $D_t$. The off-diagonal contribution to $\operatorname{tr}(X(Q_t-Y))$ is exactly $D'_t$ by the projector derivative. Thus $D'_t\ge F(t)-wD_t\ge-wD_t$. Consequently $D_0\le e^w D_1$, also when $h=0$. For $k\le650$ this is at most $2600<9000$, contradicting §3.

No assertion of existence of a close match follows from these estimates. They only constrain the global alternatives.
