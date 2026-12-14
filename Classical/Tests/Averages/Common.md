# One test excludes three sets of totals and every mixture

[Commutator argument](SkewTrace.md) · [Independent review](Reviewer2.md) · [Exact arithmetic](common_mask.py) · [Output](common_mask.txt)

**Proposed classical argument, 13 December 2026.** Suppose a positive table satisfies the [specified mixed trace laws](../../Notes/SharpSign.md). At a stationary point of charge two with the fourteen [prescribed energies and dimensions](../Cubic/Controls.md), its totals of squared entries cannot be any convex combination of the three archived arrays. The proof uses the trace laws through four and the fifth with a repeated input. It needs no seventh trace, global maximality or assumption that the transverse sums of squares vanish.

## The short contradiction for the global example

Take the 1,031-dimensional block of energy $1/5$. For each ordered pair of basis vectors $u,v$ in this block, form the primary product $u*v$. Let $U$ be the sum of the squared lengths of these products and $H$ the sum of $(u*v,X(u*v))$, where $X$ is multiplication by the primary part of the stationary point. These are the ordinary and eigenvalue-weighted totals, including the primary line.

Substituting [the bound on the unknown sums of squares](Reviewer2.md#how-robust-is-the-rejection) into the one-block inequality gives
$$
 H \le \frac{7963}{7440}U-\frac{1782263697149}{72633000}.
$$
The global example has $U<26440$. This forces $H<3761$, while the prescribed totals give $H>5927$. The same contradiction applies to any other array on this spectrum with these two inequalities. The earlier example remains a valid illustration of what the weaker tests allow.

## Bounding all the unknown square sums at once

Use the notation of [the polarized formula](SkewTrace.md#2-one-diagonal-entry-fails). We write $L$ for the commutator pairing with factor $1/2$, so the displayed matrix in that note represents $L/4$. Let $X$ have transverse eigenvalues $r_j$ and let $P_j$ be the corresponding orthogonal projectors. Write $t=c/12$, $h_j=t+r_j$. Take the mask $Y=\sum_j y_j P_j$, zero on the primary line, and the slice weight $p+qr_i$ nonnegative on the transverse spectrum. Then $L\ge 0$.

Let $z_j=\sum_{u\in j}u*u=d_jr_j x/n+s_j$ with $s_j\perp x$. Set $G_{jk}=(s_j,s_k)$ and $B_{jk}=(s_j,Xs_k)$. For $A=13858/3$, $N=196883$ and $\ell=-7/3$, the symmetric [projector bound](../../AxisMoments/MatrixTest.md) gives
$$
0\preceq G\preceq T,\qquad
T_{jk}=\frac{A}{899-\ell}
\left(U_{jk}-\ell d_j\delta_{jk}-(A-\ell)d_jd_k/N\right)
-\frac{d_jd_kr_jr_k}{n}.
$$
In fact, for any mask the projections onto the identity and the multiplication matrices contribute respectively $(\sum d_j y_j)^2/N$ and $\|\sum y_j z_j\|^2/A$ to its squared norm. On the remaining symmetric matrices $K$ has eigenvalues at least $\ell$.

Denote by $L_0$ the expression for $L$ with $G=B=0$. This is a reference value for the calculation. We allow all actual values of $G$ and $B$. With $R=\operatorname{diag}(r_j)$ the polarized formula gives
$$
 L-L_0=116p\,y^tGy+36q\,y^tGRy-4q\,y^tBy.
$$
Since $pG+qB\succeq0$ by the same weight condition on $x^\perp$, put $D=120pI+36qR$. Then, for every $\lambda>0$,
$$
 0\le L\le L_0+y^tGDy
 \le L_0+\frac{((D+\lambda I)y)^t T((D+\lambda I)y)}{4\lambda}.
$$
The last step adds the nonnegative square of $(D-\lambda I)y$ in $G$, divided by $4\lambda$, and uses $G\preceq T$. For a fixed spectrum, mask and weight, the right side is **affine in the squared totals** $W$. This gives necessary linear inequalities without introducing any new unknowns.

## Three blocks suffice

Use the weight $h_i=r_i+1/6$ and $\lambda=24$. In one-based indexing take
$$
 Y=P_1+2P_2+3P_8.
$$
These are the blocks at energies $1/15,2/15,8/15$. The upper bound simplifies to $L_0+w^tTw/24$ with $w_j=(19+18h_j)y_j$. A numerical search suggested these small integer coefficients. Rational substitution gives the following strict upper bounds.

| Input to the [old checker](../Cubic/control/check.py) | Averaged equations | Upper bound on $L$ |
|---|---:|---:|
| Global maximum example, `--global` | 154 | $-184976932$ |
| Alternative array, default | 154 | $-92963801$ |
| Earlier array, `--base` | 84 | $-2402594915$ |

The same formula bounds every convex mixture by a negative number since all three arrays use the same spectrum and dimensions. This mixes the squared totals, without claiming that mixtures of cubics produce those totals. Only the first array came with a construction attaining a global maximum of two under the weaker laws.

Reviewer #2 recomputed the three bounds independently. Run the following from the project root to check the rational arithmetic.

    python3 -B Classical/Tests/Averages/common_mask.py

The calculation leaves open whether **other** totals can work. The size of the negative numbers depends on normalization and does not measure distance to the Monster.
