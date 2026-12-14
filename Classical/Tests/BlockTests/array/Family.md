# Why the strengthened tests still allow a maximum of two

[Overview](../README.md) · [Exact checker](verify.py) · [Rank calculation](dimension.py) · [Shared products](Shared.md)

**Proposed result.** Keep the fourteen energies and dimensions of the [earlier construction](../../Cubic/Controls.md). The 154 averaged equations with zero transverse sums of squares define an affine space of dimension **430** in the 560 unordered block totals. A relatively open subset satisfies all of the following tests simultaneously.

* All totals are strictly positive. The two symmetric projector bounds hold, as do the averaged Norton inequalities.
* The two weighted commutator inequalities, both anticommutator inequalities and the intermediate product inequality of [Paths](../path/Paths.md) hold for **every** block mask and every affine weight nonnegative on the transverse spectrum.
* There is a common assignment of the auxiliary inner products satisfying the [specified shared constraints](Shared.md).
* Each array admits a positive-metric symmetric cubic with those totals, zero transverse sums, vanishing first trace, full maximum two and the old strict bound on the mean of squares for projectors of rank at least 268.

**Scope.** The last item is an existence statement about cubics. The preceding two concern numerical constraints derived from the trace identities. We do not assert that the same cubic realizes the auxiliary inner products, the trace substitutions used to evaluate those inequalities or the full multiplication laws. This limits what one can infer from these tests, even when global maximality is known.

## 1. What varies

Write $x=e-\omega/12$, $n=(x,x)=11/12$, $X=F_x$, $a=5/3$, $x*x=ax$. Use $h_i=i/15$ and $r_i=h_i-1/6$ for $i=1,\ldots,14$. The dimensions are

$$
(76912,73865,1031,22652,5060,514,564,12048,1902,467,469,466,466,466).
$$

For the primary cubic $f$, let $W_{ijk}$ be the sum of $f(u,v,w)^2$ on an ordered triple of transverse blocks. Permuting the blocks preserves the total. Introduce the radial label zero only when specified, with $d_0=1$, $r_0=a$ and $W_{0jk}=\delta_{jk}d_jr_j^2/n$. For transverse $i,j$ write

$$
 (U_{ij},H_{ij},H_{2,ij})=\sum_{k=0}^{14}(1,r_k,r_k^2)W_{ijk}.
$$

Set $D=\operatorname{diag}(d_i)$, $R=\operatorname{diag}(r_i)$ on transverse labels. Write $r^j$ for the column of powers, $r^0=\mathbf1$.

Two exact inputs, [A](final1.py) and [B](final2.py), were found by optimizing inside the equalities with the earlier projected operator's free eigenvalue chosen as $-1$ and $-2$ respectively. That restriction served only to find examples. We remove it in §3. The checker fixes 375 scaled entries as rationals, solves for the other 185 by elimination and substitutes back into all equations. A stored integer $k$ stands for $k d_i d_j d_l/10^{16}$ on block triple $(i,j,l)$.

[The checker](verify.py) repeats the old variance, Gaussian comparison and Bernstein calculations. It verifies the strict bounds $w_*<0.0000081$ on coefficient variances and $0.89$ on the square root of the largest of the 560 comparison ratios. By the [sphere construction and Gaussian argument](../../Cubic/Controls.md#2-realizing-the-sums-with-global-maximality) there is a cubic with these totals and the required strict transverse margin. Consequently its full maximum is two. All strict numerical inequalities persist under small changes in the totals.

## 2. Counting the independent choices

The [eleven equations per block](../../Cubic/Controls.md#1-the-rational-data) are linear in the totals. We treat them as tests, without needing their necessity for every hypothetical table. For a variation $Z$ of the symmetric array define
$$
 C_{ijk}=\sum_{l,m,s=1}^{14}r_l^i r_m^j r_s^k Z_{lms}.
$$
Indices zero through thirteen in each slot give an invertible change of coordinates by the Vandermonde determinant. Transforming the block label of each equation too makes the system sparse. Reduce any power fourteen by the monic polynomial with the fourteen $r_i$ as roots. [Exact elimination](dimension.py) gives the following counts.

| Homogeneous constraints | Rank | Free parameters |
|---|---:|---:|
| All 154 rows | 130 | 430 |
| Also fix $U$ | 185 | 375 |
| Also fix $H$ | 230 | 330 |

In particular all 55 entries of a symmetric form on the ten-dimensional complement of $1,r,r^2,r^3$ in $U$ are free to vary locally. The remaining issue is whether an inequality that holds with equality could make this count misleading.

## 3. Why no hidden equality reduces the dimension

Let $T=\Delta U$ and $J=\Delta H$. In the homogeneous equations the six lowest mixed rows give
$$
 T r^k=0\quad(0\le k\le3),\qquad J r^k=0\quad(0\le k\le2).
$$
The additional row $z^4-z^3w$ gives $Jr^3=Tr^4$. These relations keep every forced zero direction of the tested matrices fixed.

For each endpoint weight $w=p+qr$ with $(p,q)=(1/10,1)$ or $(23/30,-1)$, [exact elimination](default.txt) checks the following kernels and a positive definite principal submatrix of the complementary size. Every affine weight nonnegative at the fourteen points is a nonnegative combination of these two.

| Matrix after projection | Kernel | Rank |
|---|---|---:|
| Lower skew | $1,r,r^2,r^3$ | 10 |
| Upper skew | $1,r$ | 12 |
| Both symmetric tests | $1,r$ | 12 |
| Intermediate product | $1,r,r^2,r^3$ | 10 |

**Projected operator.** On the radial coordinate and the transverse polynomials of degree at most three the variation vanishes. On the weighted orthogonal complement the old construction has eigenvalue $-1$ or $-2$, both strictly between $-7/3$ and $155/3$. Hence both projected bounds persist.

**Skew.** In the [lower skew form](../path/Paths.md#1-remove-the-known-skew-direction-in-each-block) the unprojected variation is
$$
 568pT+124q(RT+TR-J).
$$
It kills the four listed vectors, including $r^3$ by the last row identity above. The matrix $B$ in the subtracted projection changes by $TR-J$, killing the same four vectors. Its transpose variation kills degrees through two. For each kernel vector $y$, the column $\operatorname{diag}(m_i)^{-1}By$ is affine in $r$, as checked by rational divided differences. Multiplying it by $w$ raises the degree to at most two. Thus the transpose variation kills it as well. For the upper form, the changed sign and the extra half-norm term leave the two indicated zeros fixed by the same reasoning.

**Symmetric.** The unprojected variations are combinations of $T,J,RT,TR,RTR$, all killing $1,r$. The varying part of the last projection matrix is $TR-2(899+\rho)RT/A+J$, with $A=13858/3$ and $\rho=7/3$ or $-155/3$. It and its transpose kill degrees through two. The normalized projected columns on $1,r$ are again affine, verified exactly.

**Intermediate product.** Its change before subtracting the block projections is
$$
 (148/3)pT+q\big((47/3)(RT+TR)-18J\big).
$$
The subtracted expression is $U\operatorname{diag}(w)D^{-1}U$. On degrees up to three only $T\operatorname{diag}(w)D^{-1}U$ can contribute to its change. The checker verifies that $D^{-1}U r^k$ has degree at most two for $k\le2$. At $k=3$ its cubic coefficient is $-7/3$. Hence the only possible change is $-(7/3)qTr^4$, exactly the change of the first expression because $47/3-18=-7/3$.

All these matrices therefore stay positive semidefinite on a neighborhood in the **entire** affine space. [The joint calculation](Shared.md) verifies persistence of the additional auxiliary data. The count refers to block totals, with no claim that it counts inequivalent solutions to the full trace identities.
