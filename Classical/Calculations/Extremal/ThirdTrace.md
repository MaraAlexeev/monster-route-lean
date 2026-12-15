# A weight-eight check of the action in grade three

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

Let $V$ have central charge 24, $V_1=0$, $\dim B=\dim V_2=196884$ and a nondegenerate invariant symmetric form normalized at the vacuum. For dual bases $b_i,b^i$ of $B$, assume $\kappa_k=\sum_i(b_i)_{3-k}b^i$ belongs to the vacuum Virasoro family through $k=8$. These conditions hold in the strongly rational holomorphic case by [Höhn, Theorem 3.1](https://arxiv.org/pdf/math/0701626#page=13) and the trace pairing in [Positivity, §5](../../Papers/Positivity.md), extended to each degree with the factor $(-1)^k$. In this note use ordinary VOA indices $a_j$, so $o(a)=a_{\mathrm{wt}(a)-1}$.

For primaries $X,Y$ of weight three and $a$ of weight two, the following identity holds.

$$
\operatorname{tr}_{B}(X_2a_1Y_2)=-104(X,a_1Y). \tag{1}
$$

This checks the matrix entry needed in [Recursion, §3](../../Papers/Recursion.md) without using an alternating fifth trace. The derivation uses the sphere residue procedure of [Sphere, §2](../../Notes/Sphere.md) with different external weights.

## The sphere calculation

Write $z_{ij}=z_i-z_j$ and $w=(3,2,3)$. The three-point vacuum function in the order $X,a,Y$ is

$$
F(z)=Qz_{12}^{-2}z_{13}^{-4}z_{23}^{-2},\qquad Q=-(X,a_1Y).
$$

The exponents are fixed by global conformal covariance. The sign follows by putting $Y$ at zero, sending $X$ to infinity and using the adjoint of the weight-three primary.

Insert $b_i$ at $u$ and $b^i$ at zero in the vacuum function, summing over $i$. Call the result $R(u,z)$. Multiply by $P(u)=\prod_{i=1}^3(u-z_i)^{w_i}$. The coefficient of $u^4$ at infinity is the trace on $B$ of the ordered product of the three fields. Indeed $P$ is monic of degree eight, the outer state is quasi-primary of weight two, and its leading power at infinity is $u^{-4}$. Taking the coefficient at exponents $(-3,-2,-3)$ in descending radii now gives the left side of (1).

By partial fractions the coefficient at infinity equals the coefficient at zero minus the Taylor contributions of principal parts at the other poles. At either weight-three field the pole order of a weight-two test is at most three. The possible fifth pole has zero vacuum pairing by primarity and unequal weights, and the fourth would have weight one. Thus the endpoint poles disappear on multiplying by $P$.

At $z_2$ only the fourth pole survives, with coefficient $F(z_1,0,z_3)$ before multiplication. Put $P_2(u)=P(u)/(u-z_2)^2$. The Taylor contribution of its principal part at degree four is

$$
F(z_1,0,z_3)\left(5z_2^{-6}P_2(z_2)-z_2^{-5}P_2'(z_2)\right).
$$

To have $z_2$-exponent $-2$ one needs degree four from $P_2$, leaving a polynomial of degree two in the other coordinates. But $F(z_1,0,z_3)$ starts with $z_1^{-6}$, so the desired $z_1^{-3}$ cannot occur.

## Coefficients at zero

The pair of basis fields at $u,0$ produces $\sum_{k\ge0}u^{k-4}\kappa_k$. Only $k\le8$ can contribute. For a choice of $u$-powers $r_i$ in $P$, use $k=8-\sum r_i$, coefficient $\prod_i(-1)^{w_i-r_i}\binom{w_i}{r_i}$ and target exponents $d_i=r_i-2w_i$. Compute $\kappa_k$ from the vacuum projection of $\lambda_k$ using precisely the Gram rule of [Positivity, §2](../../Papers/Positivity.md), then add $L_{2-k}\omega/12$.

The contour Ward identity moves an outer $L_{-s}$ on the inserted vacuum word at zero to the differential operator

$$
\sum_i\left((s-1)w_i z_i^{-s}-z_i^{1-s}\partial_i\right)
$$

on the remaining function. Thus the coefficient at $d$ is the sum of inner coefficients at $d+s e_i$ with factors $(s-1)w_i-d_i-s$. After all Virasoro modes are removed, ordinary binomial expansion gives the coefficient of $F$. The [exact check](check_three_point.py) gives the following factors of $Q$ for $k=0,\ldots,8$.

$$
0,\quad0,\quad0,\quad-98442,\quad686555,\quad-1814952,\quad
2316771,\quad-1442696,\quad352868 .
$$

Their sum is $104$, proving (1). The arithmetic script uses [the same vacuum pairing routine](check_positivity.py) as the positivity check and recomputes the projections through eight.

For $X=b_0c-T(b_1c)/2$ the ordinary commutator gives $X_2=[L_b,L_c]$ on $B$, where $L_b$ denotes multiplication. Therefore (1) determines the pairing between any two such states with the insertion of $a_1$ directly from the multiplication table. Whenever these states span the grade-three primaries with nondegenerate restricted form, this determines the full primary compression. No positivity is used in (1).
