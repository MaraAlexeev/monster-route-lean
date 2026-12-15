# A gap of one thousand for the integer overlap

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December. [GenericReview §§3–4](GenericReview.md) passes, including the use of [FirstOrbit](../Notes/FirstOrbit.md). I obtain two stronger bounds.

* **A positive overlap is at least 1,001.** This holds for every splitting, with no restriction on its dimensions. In particular, for $k\le1000$ the better orientation of that very splitting preserves the cubic. For this strengthening I use the primary square bound $\|F_x\|_{\rm op}^2\le8464/564$ for unit $x$. The earlier finite-dimensional derivation from the four mixed trace laws is recalled below.
* For dimensions $98,579$ and $98,304$, the locus $k\le3732$ has real dimension at most **3,415,267**. This refinement of §4 uses the four trace laws directly.

These are proposed improvements for further review. [Exact rational checks](overlap_check.py) include the finite comparison in §5. No existence of a splitting with small overlap follows.

## 1. Checks on the original argument

Write $n=196883$, $A=13858/3$, $C=3718^2/(3\cdot282^2)$ and $q=9626/20787$. Use the [StateCheck §7](StateCheck.md) normalization of $R$, $Q=R/282$, $L=\operatorname{im}Q$ and mixed projector $P$. Lower-case $g$ denotes the sign with the better orientation, $T=\wedge^2g$ and $D_g=(I-Q)TQ$. Put $b=g^{\otimes3}f$ and $t=\|b-f\|$. Matrix norms without subscripts are Frobenius.

The identity $T=I-2P$ gives $D_g^*D_g=4(QPQ-(QPQ)^2)$. Thus the exact rank equals $k$ and the squared norm is the sum of the $4\lambda(1-\lambda)$ over the fractional eigenvalues. The rearranged symmetric block costs three times the squared exterior norm, since the full ordered-index norm costs four and the skew block costs one. The two off-diagonal blocks in each commutator give matching factors of two. With $a=1-t^2/(2An)\ge0$, this gives
$$
 k\ge\|D_g\|^2\ge C(1-q)\frac{t^2}{A}\left(1-\frac{t^2}{4An}\right). \tag{1}
$$
This bound is increasing on the chosen interval $0\le t^2\le2An$.

For the correction theorem let $H_i=B_i-F_i$ be slices of $b-f$, put $Y_{ij}=\langle H_i,H_j\rangle$ and $Z=\operatorname{skew}(\langle B_i,F_j\rangle)$. The two cross Grams of the differences with the endpoints are $-Y/2+Z$ and $Y/2+Z$. Both have squared norm $\|Y\|^2/4+\|Z\|^2$. In the tetrahedron calculation the third trace gives the factor $899$, the traceless residual costs $3\cdot155/3$, and the squared sum over the three pairings gives the lower bound $-\|Y\|^2/2$ on the four-difference tetrahedron. This verifies
$$
744t^2\le(131/338)\|Y\|^2+(93/169)\|Z\|^2.
$$
Write $R_*^2=251472/131$. With left skew velocity $V$, the derivative of the overlap $\langle b,f\rangle$ is $-3\langle V,Z\rangle$. Consequently
$$
 \|\nabla t\|=3\|Z\|/t\ge78\sqrt2\sqrt{1-m/R_*^2},
 \qquad m=\operatorname{tr}(Y^2)/t^2. \tag{2}
$$
This is used where $0<t$ and $m<R_*^2$. Bounding $m\le t^2$ gives the old correcting length by integration. Compactness of each intermediate level band and finite length justify the limiting stabilizer. At $t=R_*$, (1) exceeds $12.92$. For $k\le12$ one therefore reaches a stabilizer in length at most $\pi t/(156\sqrt2)$. Exterior velocity costs at most $\sqrt2$ per unit length, and the endpoint exterior action preserves $L$. For positive $t$ this gives the inconsistent bounds $0.0067<\|D_g\|^2/t^2\le12\pi^2/156^2<0.0049$. I find no loss of a rank factor and no need to assume the endpoint is itself an involution.

## 2. The dimension estimate

Let $\rho(V)$ be the exterior velocity, $D(V)=(I-Q)\rho(V)Q$, $K(V)=\sum_i F_iVF_i$. The derivative of symmetric conjugation is $[V,\cdot]$. Squaring and summing the $[V,F_i]$ gives $2A\|V\|^2-2\langle V,K(V)\rangle$. The slice pairings are $-2K(V)_{ij}$. After normalizing the slices and removing their projection this gives exactly the expression in GenericReview §4, hence
$$
 \|D(V)\|^2\ge\eta\|V\|^2,\qquad
 \eta=C\left(2-2\frac{845}{3A}-4\left(\frac{845}{3A}\right)^2\right)
 =\frac{400882196}{3713329}.
$$
The other skew eigenvalue $-1/3$ gives a larger constant. On a smooth constant-rank stratum write $X=T\ker(D_g|_L)$ and $U=\operatorname{im}D_g$. The differentiated kernel condition is $D(V)X\subset U$, with $V=\dot g g^t$. Hence the columns on $L\ominus X$ plus the rows on $U$ cover the full squared norm. Each group contains $k$ directions. The sign parametrization is immersive and rank strata admit a finite smooth semialgebraic stratification. The original whole-skew Casimir bound $2k(n-2)/\eta$ gives precisely the stated integer part.

Two savings are available.

1. Every tangent velocity anticommutes with $g$. Sum the column cost over an orthonormal basis of **only** the mixed elementary rotations, divided by $\sqrt2$. The sum of their negative squared exterior actions is diagonal. On coordinate bivectors with both ends in the first block it costs the size of the second block, and conversely. On a mixed pair it costs $(n-2)/2$. This bounds each column by $98,579$.
2. For the rows one can keep the input projection $Q$. Write $V_i$ for an orthonormal basis of $L$ in the isometric skew-matrix convention. Then
$$
 \sum_i V_iV_i^t=\frac c2 I,\qquad
 \sum_i V_i W V_i^t=\frac12 Q(W)\quad(W^t=-W),\qquad c=61008/282 .
$$
Indeed $\sum_i(V_i)_{ab}(V_i)_{cd}=Q_{ab,cd}/2$. Contract the last two free slots using the gap trace or the skew rearrangement respectively. For a unit row $W\in U\subset L^\perp$, summing the row norm over all orthonormal skew velocities gives $\sum_i\|[V_i,W]\|^2=c-\langle W,Q(W)\rangle=c$ by trace invariance and the two contractions.

Thus $\eta\dim\le k(98579+c)$. Taking the integer part gives the announced dimension.

## 3. A low rank discrepancy controls every slice

Here and below use the primary bound $r=8464/564$ on squared operator norms of unit slices. In the earlier chain [FifthFromRanks](../AxisMoments/FifthFromRanks.md) supplies the repeated fifth trace, [SharpSign §§2–3](../Notes/SharpSign.md) gives the primary cubic ceiling and [SignRank §1](../Notes/SignRank.md) passes to operator norms. I use that chain as input. I reran both arithmetic checks, including the vanishing squared discrepancy with no fifth-order reduction. Equivalently the strengthening can be read with the displayed slice bound stipulated. The fourth trace gives, for a unit $x$,
$$
 \|F_x^2\|^2=\tfrac{644}3\|F_x x\|^2+\tfrac{2050}9<59^2,\qquad
 2\sqrt r<31/4.
$$
All endpoint bounds apply equally to $b$. Suppose $k\le1000$ and $t>0$.

**Discarding 2,000 input directions.** For any orthogonal projection $P_0$ of rank $p\le2000$ and any traceless symmetric matrix $X$,
$$
 \frac12\sum_{u\in\mathcal B(\ker P_0)}\|[X,F_u]\|^2\ge1064\|X\|^2 . \tag{3}
$$
Use an adapted orthonormal basis and normalize $\|X\|=1$. Let $S=\langle X,K(X)\rangle$ and $T_0=\langle |X|,K(|X|)\rangle$. The full sum with the factor $1/2$ is $A-S$. Since $|\operatorname{tr}(XF_uXF_u)|\le\operatorname{tr}(|X|F_u|X|F_u)$ by diagonalization, the total negative part of these signed traces is at most $(T_0-S)/2$. Also $\sum_{u\in\mathcal B(\operatorname{im}P_0)}F_u^2=K(P_0)$. The retained cost is therefore at least
$$
 A-(T_0+S)/2-\langle X^2,K(P_0)\rangle .
$$
Write $|X|=\sqrt{\alpha/n}\,I+E$, $\operatorname{tr} E=0$, so $\|E\|^2=1-\alpha$. Then $S\le899$ and $T_0\le899+(A-899)\alpha$. The operator $K(P_0)$ has norm as an endomorphism of the primary space at most $59\sqrt p$ by testing on $xx^t$ and using $K(xx^t)=F_x^2$. Its traceless part has Frobenius norm at most $899\sqrt p$. Expanding $|X|^2$ therefore gives
$$
 \langle X^2,K(P_0)\rangle
 \le\alpha Ap/n+(1-\alpha)59\sqrt p+2\sqrt{\alpha(1-\alpha)}\,899\sqrt{p/n}.
$$
The resulting lower bound is at least $1081(1-\alpha)+1813\alpha-182\sqrt{\alpha(1-\alpha)}\ge1064$ by the two-by-two determinant. This proves (3).

The difference $R_b-R_f=282(TQT^t-Q)$ has rank $2k$, since each of the two equal-rank ranges loses $k$ dimensions outside their intersection. Restrict the input to $x\wedge u$ with fixed $x$. The kernel in $u$ has codimension at most 2,000. On it the four-vector formula gives
$$
 [H_x,F_u]=-[B_x,H_u].
$$
The scalar term in the exterior action cancels. Apply (3), then sum the other side over all $u$. Since $\sum H_u^2=Y$ by tensor symmetry, this yields
$$
 1064\|H_x\|^2\le 2\operatorname{tr}(B_x^2 Y). \tag{4}
$$
In particular, writing $\ell=\sqrt{\|Y\|_{\rm op}}=\sup_{\|x\|=1}\|H_x\|$,
$$
 1064\ell^2\le118t\sqrt m,\qquad
 1064\le2a_b,\quad a_b=\frac{\langle Y,K_b(Y)\rangle}{\operatorname{tr}Y^2}.
$$
For the second inequality sum (4) on an eigenbasis of $Y$ with the eigenvalues as weights.

## 4. Initial conditions and a differential estimate

For $a_f,a_b$ the argument of [ApproximateSign](../AxisMoments/ApproximateSign.md) gives, **without any stationarity hypothesis**,
$$
 a_f,a_b\le a_*:=52+\frac{t^2}{42m}+\frac{11t}{\sqrt m}. \tag{5}
$$
Indeed diagonalize a unit slice $F_x$ and let $z_i$ be the diagonal of $Y$ there. Hölder gives $|\langle F_x,Y\rangle|^2\le59(\sum z_i^{4/3})^{3/2}\le59t^2\sqrt{\operatorname{tr}Y^2}$. Use the spectrum of $K$ on the scalar, slice and residual spaces with slice normalization $A$. This proves (5) since $A/n<1/42$ and $(899-155/3)59/A<11$.

Initially $a_b\ge532$ implies $\sqrt m<t/40$. By (1) we have $t^2<149000$. A sharper count now follows. Put $\delta=\|(I-J)T_{\rm sym}J\|^2$ for the slice projector $J$ and symmetric conjugation $T_{\rm sym}$. The cross Gram gives
$$
 \|D_g\|^2\ge C\delta
 =\frac{C t^2}{A}\left(1-\frac{m/4+\|Z\|^2/t^2}{A}\right).
$$
For skew $V$, symmetrizing $V$ acting on the first slot of $f$ gives squared norm $(A\|V\|^2-2\langle V,K(V)\rangle)/3\le1540\|V\|^2$ by the skew spectrum. Pairing with $b-f$ gives $\|Z\|^2\le1540t^2$. Thus
$$
 \|D_g\|^2>t^2/121,\qquad t^2<121000,\qquad \ell<18.5. \tag{6}
$$
The last estimate uses (4) and $\sqrt m<t/40$. No rank bound will be needed along the correcting path.

Take unit-speed negative gradient for $t$ in the full group, so $V=-Z/\|Z\|$. In the following $t,m,\ell$ vary with path length $s$, with $t_0$ the initial distance. For a maximizing unit input $x$ of $\|H_x\|$, differentiate its squared norm using $\dot B_x=[V,B_x]-B_{Vx}$. The contribution before doubling from $-B_{Vx}$ is
$$
 \langle F_x,B_{Vx}\rangle=(Vx)^t(AI-Y/2+Z)x=-\|Zx\|^2/\|Z\|\le0,
$$
since $Yx=\ell^2x$. The commutator has norm at most $2\sqrt r$. This holds for every maximizing $x$, hence by the upper derivative of a maximum,
$$
 \ell(s)\le18.5+31s/4 . \tag{7}
$$

There is a second estimate, valid at every point with $t>0$:
$$
 3m\le \ell^2+8a_* . \tag{8}
$$
In an eigenbasis of $Y$ with eigenvalues $y_i$, sample $(i,j,l)$ with probabilities $(b-f)_{ijl}^2/t^2$. Each $y_i$ has mean $m$, second moment at most $\ell^2m$, and a pair has mixed moment $m\langle Y,K_{b-f}(Y)\rangle/\operatorname{tr}Y^2$. The latter is at most $4ma_*$ by squaring differences of entries and using (5). Nonnegative variance of the sum proves (8).

## 5. Correcting the sign and using its original rank again

Equations (2), (5), (7) and (8) give a correcting path of length at most $t_0/84$. Here are the finite details to make the margins checkable. Divide this length into twelve equal pieces of length $h=t_0/1008$. Use the following successive lower bounds on $-\dot t$ and comparison values for $\sqrt m$.

| Piece | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $v_i$ | 96 | 92 | 87 | 86 | 86 | 85 | 84 | 83 | 81 | 80 | 77 | 75 |
| $z_i$ | 26.5 | 26.5 | 26.5 | 27 | 27 | 27.5 | 28 | 28.5 | 29.5 | 30 | 31 | 32 |

On piece $i$ use $t\le u_i=348(1-\sum_{j<i}v_j/1008)$ by induction, and $\ell\le w_i=18.5+(31/4)348i/1008$ by (7). In every column,
$$
 3z_i^2\ge w_i^2+8\left(52+\frac{u_i^2}{42 z_i^2}+\frac{11u_i}{z_i}\right),\qquad
 v_i^2\le110^2\left(1-\min(w_i^2,z_i^2)/1919\right).
$$
The first inequality and monotonicity in (8) force $m\le z_i^2$, and also $m\le\ell^2$. The second inequality and (2) now prove the speed bound and keep the gradient nonzero until the target is reached. Since $\sum v_i=1012>1008$, the flow reaches the stabilizer within the claimed length. As in FirstOrbit, a finite-length endpoint of the path with positive $t$ would extend by the same nonzero gradient bound.

Finally fix an orthonormal basis of the $k$ active input columns of $D_g$ in $L$. At each time their exterior images are orthonormal skew matrices $V_i$ in a rotated copy of $L$. For any unit $x$,
$$
 \sum_i\|V_i x\|^2\le\frac{\sqrt{65000 k}}{564}.
$$
Indeed the map $V\mapsto Vx$ on that copy has squared singular values given by the gap matrix $G(xx^t)/564$ in the rotated coordinates. This follows by contracting the projector kernel as in §2, with $564=2\cdot282$. Its numerator has squared Frobenius norm $19024+3036\|F_x x\|^2<65000$ by the [gap polynomial](GapOperator.md). Apply Cauchy to its largest $k$ eigenvalues.

Consequently $\sum_i\|[V,V_i]\|^2\le4\sqrt{65000k}/564$ at every time. Project onto the original $L^\perp$ and integrate from the stabilizer, where these columns vanish after projection. The triangle inequality in the direct sum of columns and (6) give
$$
 \frac{t_0^2}{121}<\|D_g\|^2
 \le \frac{4\sqrt{65000\cdot1000}}{564}\frac{t_0^2}{84^2}
 <\frac{t_0^2}{121}.
$$
Thus $t_0=0$, proving the gap. The argument uses the original integer rank at both ends. The same reasoning applies to the rank of $(I-Q)(\wedge^2g)Q$ for any orthogonal $g$, allowing the global sign choice.

## 6. Limit and next test

Neither the dimension estimate nor the rank exclusion produces an exceptional splitting. The small principal-angle sum by itself gives no small integer rank. Continuous small perturbations of a true sign can have generic full overlap.

A useful next test is to bound the sum of the top $p$ eigenvalues of $F_x^2$ more tightly than $59\sqrt p$, and the corresponding sum for $G(xx^t)$ more tightly than $\sqrt{65000k}$, uniformly in unit $x$. Both concern symmetric operators indexed by one primary direction.

For a control take the primary maximizing vector in the Ising example of SharpSign. Put $N=47/192$ and $a=23/12$. After normalizing the vector, the $F_x$ eigenvalues are $a,-1/24,11/24,1/48$ divided by $\sqrt N$. The line of $x$ contributes zero to $G(xx^t)$, and the transverse eigenvalues are $1/3+h(a-h)/N$ for the three transverse numerators $h$. The block with $h=11/24$ has dimension 4,371. Thus the two sums at $p=2000$ and $k=1000$ are $243995/141$ and $144000/47$, respectively. This leaves substantial slack in the control. It does not bound either sum away from the maximizing direction.
