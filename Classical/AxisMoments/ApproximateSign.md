# From an approximate sign change to an exact symmetry

[Extending a specified map](PartialSymmetry.md) · [What random splittings miss](RandomSigns.md) · [Exact bounds](partial_symmetry.py)

**Proposed classical argument for human review · 12 December 2026.** A symmetry of order two splits a real vector space into a positive and a negative part. In a basis adapted to the splitting, the cubic entries with an odd number of negative indices must all vanish. How close to zero would suffice?

The idea is to choose the splitting with the least error, imposing a small penalty for changing the dimension of the negative space. Flipping the sign of a single direction then places an upper bound on the error in that direction. We compare two evaluations of a product of four cubics, giving the greatest weight to the directions with the most error. Below a threshold, the two bounds are incompatible unless the error vanishes.

Use the [hypotheses on the primary table](PartialSymmetry.md#assumptions-and-consequences), including the bound of 4 on the operator norm of every unit slice. The primary dimension is $d=196883$ and $A=13858/3$. Use the unscaled cubic $f_0$ for the following tests.

* **A small total error suffices.** Take any orthogonal splitting with $k_0$ negative directions. If the sum of squares of its odd entries, counting all ordered triples, is at most **138,580**, then an exact sign exists with negative dimension differing from $k_0$ by at most 600. This is a useful conclusion when $k_0$ is far from zero. The exact sign may use different subspaces.
* **Twenty missing directions are allowed.** Suppose there are 98,304 negative directions among the visible coordinates and at most twenty directions left unassigned. It suffices that the odd entries vanish on visible triples. Under the proposed [lifting](../Notes/Orbifold-next.md#consequence-for-recognition) and [involution](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) arguments this would identify the VOA as Moonshine.
* **Comparison of two tables.** If two such primary cubics agree on triples from a common subspace of codimension at most twenty, they are orthogonally isometric. This does not specify the isometry on the common subspace. With [at most three missing directions](PartialSymmetry.md) the given partial isometry extends uniquely.

These are sufficient conditions. We have no argument forcing a good splitting. The [earlier test](../Notes/FirstOrbit.md) used a tolerance below 480, with no slice bound, and preserved the negative dimension exactly. Here the extra input and freedom to vary the dimension allow a larger error. It is still just over 0.015% of the squared norm $dA$ of the whole cubic.

## The comparison

For two primary cubics $f_0,g_0$ put

$$
 M=d-\langle f_0,g_0\rangle/A
   =\|f_0-g_0\|^2/(2A).
$$

For a trial sign $s$ take $g_0=s^{\otimes3} f_0$. The odd sum is $AM/2$, so the stated tolerance is $M\le60$. In the comparison of different tables minimize $M$ over relative orthogonal alignments. In the sign problem minimize

$$
 M(s)+\delta\,|k(s)-k_0|,\qquad \delta=1/10,
$$

over all orthogonal matrices with square one, including the identity. Here $k(s)$ is the dimension of the negative space. The minimum exists by compactness. For ordinary alignment take $\delta=0$.

**Claim.** At either minimum, $M\le60$ forces $M=0$. In the sign case, the initial splitting with $M\le60$ then gives $|k(s)-k_0|\le600$ at the minimum. The comparison case proves squared distance greater than 554,320 for inequivalent tables.

Before proving the claim, consider omitting $k\le20$ directions. In the sign problem, give all omitted directions the same sign, choosing between the two possibilities. Among entries with one omitted index, at most half their total squared norm has wrong parity for the better choice. Entries with two or three omitted indices can all count against us. If $a,b,c$ are squared norms of the original cubic with slots in the fixed orders omitted-visible-visible, omitted-omitted-visible and omitted-omitted-omitted, the odd sum is bounded by

$$
 \tfrac32a+3b+c\le\tfrac32(a+2b+c)=3Ak/2 .
$$

Thus $M\le3k\le60$. The chosen $k_0$ lies between 98,304 and 98,324. Of the two possible negative dimensions 96,256 and 98,304 for a nontrivial VOA involution, only 98,304 lies within 600. This gives trace 276 on full weight two. We give the two-table version at the end.

## Proof of the claim

Rescale to $f=f_0/\sqrt A$, $g=g_0/\sqrt A$ so each family of slices $F_i,G_i$ is orthonormal. Let $r$ bound the squared operator norm of all unit slices **before** rescaling. We use $r=16$. We will also verify the weaker comparison $M\le4\Rightarrow M=0$ at an ordinary minimum using only the [two rank bounds and the two traces](RankIdentity.md).

Put $K_f X=\sum_iF_i X F_i$, and similarly for $K_g$. On symmetric matrices each acts by $1$ on the metric, $\beta=899/A$ on its slices and $B=155/(3A)$ or $-7/(3A)$ on the remaining space.

### Which directions can be flipped?

The cross Gram matrix $(\langle F_i,G_j\rangle)$ is symmetric at an ordinary minimum by differentiating in every skew direction. In the sign problem conjugation by $s$ transposes the cross Gram matrix, since $s$ exchanges the cubics. Thus its skew part anticommutes with $s$. Every skew direction $L$ anticommuting with $s$ occurs in the first variation of $s$ within its class, since $[L/2,s]=Ls$. In either case the variation of the overlap is, up to sign, three times the contraction of the cross Gram with the skew direction. Taking that direction to be the skew part proves symmetry also in the sign case.

Diagonalize the cross Gram, simultaneously with $s$ when present. Write its diagonal as $1-y_i$. It has operator norm at most one as the cross Gram of two orthonormal families, so $Y=\operatorname{diag}(y_i)\ge0$ and $\operatorname{tr}Y=M$. Flip any one of these eigenlines, spanned by a unit $x$, in the second cubic. In the sign problem this changes the negative dimension by one, so the overlap of the rescaled cubics can improve by at most $\delta$. Expand $(I-2xx^t)^{\otimes3}$ to get

$$
 \langle F_x,G_x\rangle\ge 2\langle F_x x,G_x x\rangle
     -\tfrac43 f(x,x,x)g(x,x,x)-\delta/6\ge-2r/A-\delta/6 .
$$

The last bound uses $\|2I-4xx^t/3\|_{\rm op}=2$. Thus $0\le Y\le l I$ with $l=1+2r/A+\delta/6$.

### Weight the contraction by the error in each direction

Suppose $M=\operatorname{tr}Y>0$, and set

$$
 \begin{gathered}
 H=f-g,\quad R=\operatorname{tr}Y^2,\quad m=R/M,\quad
 v=\operatorname{tr}Y^3/R,\\
 C=(K_f+K_g)/2,\quad
 a=\langle Y,CY\rangle/R,\quad b=\|CY\|^2/R.
 \end{gathered}
$$

Here $\operatorname{tr}Y^j$ means the trace of the $j$th power. The slices $H_i$ of $H$ have Gram $2Y$ and squared projection norm $y_i^2$ onto the first slice space. Put $K_H(X)=\sum_iH_i X H_i$, so $K_H(I)=2Y$ and $0\le K_H(Y)\le4C(Y)$ by expanding the square of the sum instead of the difference.

Write $T$ for contraction of four cubics on a tetrahedron, one cubic at each vertex with one index shared along each edge. By the third trace,

$$
 2\beta M=3\sum_i\langle H_i,K_fH_i\rangle-\tfrac12 T(H,H,H,H).
$$

Indeed the two endpoint expressions with $K_f$ and $K_g$ coincide since $T(f,f,f,g)=T(g,g,g,f)=\beta\langle f,g\rangle$. The sum is at most $2BM+(\beta-B)R$. For $U_z=\sum_i z_i H_i\otimes H_i$ and $S$ the full four-slot symmetrization, this gives

$$
 3\|S U_{\mathbf1}\|^2/(4R)
 =1+T(H,H,H,H)/(2R)
 \le U-V/m,\qquad U=1+3(\beta-B),\quad V=2(\beta-3B).
$$

To bound this norm from below, weight the internal edge by the individual slice discrepancies $y_i$. For any nonnegative vectors $z,t$ the three pairings give

$$
 3\langle S U_z,S U_t\rangle
 =4\sum_i z_i t_i y_i^2
 +2\sum_{ij}z_i t_j\operatorname{tr}(H_i H_j H_i H_j).
$$

The last sum before the factor two is bounded in absolute value by
$\langle K_H(\operatorname{diag}z),K_H(\operatorname{diag}t)\rangle$,
since $|\operatorname{tr}(H_i H_j H_i H_j)|\le\operatorname{tr}(H_i^2 H_j^2)$ and $\sum z_i H_i^2=K_H(\operatorname{diag}z)$ by symmetry. For the pairing with $U_{\mathbf1}$ there is a sharper lower bound. For each fixed $i$ the tensor $Z_{jab}=(H_i H_j)_{ab}$ is symmetric in $j,b$. The three placements of the distinguished slot $a$ give tensors with equal norm and equal cross pairings. Their sum has nonnegative squared norm. Each cross pairing is therefore at least $-\|Z\|^2/2$. This gives

$$
 \sum_j\operatorname{tr}(H_i H_j H_i H_j)
 \ge-\tfrac12\sum_j \operatorname{tr}(H_i^2 H_j^2).
$$

Indeed the left side is the pairing with that transposition and the right side is $-\|Z\|^2/2$. Hence, with $u=\langle Y,K_H Y\rangle/R\le4a$,

$$
 \frac{3\langle S U_{\mathbf1},S U_y\rangle}{4R}\ge v-u/2,
 \qquad \frac{3\|S U_y\|^2}{4R}\le l v+8b.
$$

Here the Hilbert–Schmidt norm is monotone in positive semidefinite order, as follows by tracing the product of the sum and difference.

Sample a triple $i,j,k$ with probability $H_{ijk}^2/(2M)$. The sum $y_i+y_j+y_k$ has mean $3m$ and second moment $3m(v+u)$. Nonnegative variance gives $v\ge3m-u$. Expanding the nonnegative square $\|S U_{\mathbf1}-t S U_y\|^2$ with $t=4/5$ gives

$$
 U-V/m\ge 2t(v-u/2)-t^2(l v+8b)
 \ge k m-Pa-Qb,
$$

where $k=3(2t-l t^2)>0$, $P=4(3t-l t^2)$ and $Q=8t^2$.

## Bounding the slice projection and checking the constants

The fourth trace for the original unscaled unit slice $F_x^0$ reads

$$
 \operatorname{tr}((F_x^0)^4)=\tfrac{644}{3}\|F_x^0 x\|^2+\tfrac{2050}{9}.
$$

The largest squared operator norm across all unit slices is attained. Calling it $r_*$ gives $r_*^2\le644r_*/3+2050/9$, hence $r_*<216$. This proves the unconditional choice of $r$ above.

For any unit $x$, diagonalize $F_x$ and let $z_i$ be the diagonal of $Y$ in that basis. Then $z_i\ge0$, $\sum z_i=M$ and $\sum z_i^2\le R$. Hölder, followed by interpolation $\sum z_i^{4/3}\le M^{2/3}R^{1/3}$, gives

$$
 \frac{|\langle F_x,Y\rangle|^2}{R}
 \le \frac{\sqrt{(644r/3+2050/9) M}}{A\sqrt m}.
$$

Taking the supremum over unit $x$ bounds the relative squared projection of $Y$ onto the first slice space. The same holds for the other one. If $M\le M_0$, choose $p$ with $p^2\ge(644r/3+2050/9)M_0/A^2$. The spectra and convexity of squared norm give

$$
 a\le B+(1-B)M_0/(dm)+(\beta-B)p/\sqrt m,
 \qquad
 b\le B^2+(1-B^2)M_0/(dm)+(\beta^2-B^2)p/\sqrt m .
$$

Put $c=9/5$ and use $1/\sqrt m\le(c+1/(cm))/2$. The two bounds would imply

$$
 k m+E/m\le W,
$$

where

$$
 \begin{aligned}
 D&=p[P(\beta-B)+Q(\beta^2-B^2)],\\
 E&=V-[P(1-B)+Q(1-B^2)]M_0/d-D/(2c),\\
 W&=U+PB+QB^2+cD/2.
 \end{aligned}
$$

In each row $E>0$ and $4kE>W^2$, contradicting the arithmetic–geometric mean inequality. The [rational check](partial_symmetry.py) verifies both rows, with $4kE-W^2>1/200$.

| Squared slice bound $r$ | Error bound $M_0$ | Projection parameter $p$ | Penalty $\delta$ |
|---:|---:|---:|---:|
| 16 | 60 | $102/1000$ | $1/10$ |
| 216 | 4 | $94/1000$ | 0 |

For ordinary alignment the first row also works. The upper bound on $Y$ remains valid when we enlarge $\delta$ in that bound alone. This proves the claim.

## A consequence for missing directions

Suppose $f$ and $g$ agree on $W^3$, with $E=W^\perp$ of dimension $k$. Before the unrestricted optimization, rotate $g$ only on $E$ to make its cross pairing with $f$ on $E\otimes W\otimes W$ nonnegative, possible even by the choice of sign. Put $h=(g-f)/2$ and let $a,b,c$ be the squared norms of its blocks with the fixed slot orders $EWW,EEW,EEE$. The average of the two squared norms on the first block is at least $2a$ by the chosen sign. Those on the other blocks average at least $b,c$ by convexity. The orthonormal slice condition on the $E$ directions gives $k\ge2a+2b+c$. Therefore

$$
 M=2\|h\|^2=6a+6b+2c\le3k-c .
$$

For $k\le20$ with $r=16$, or $k=1$ with $r=216$, this forces an isometry after unrestricted optimization. The isometry may move the originally visible subspace. Neither argument produces the initial splitting needed for a nontrivial self-isometry.

[Back to the investigation](README.md) · [Licenses and reuse](../../LICENSING.md)
