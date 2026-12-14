# A finite test using two freely chosen points

Let $Z_{V,g}$ denote the sphere sewing series for a holomorphic VOA at central charge 24. Label the standard examples by 0 for Moonshine and 1 through 70 for the nonzero weight-one spaces in Schellekens' list. We use the hypotheses and normalization of [Carpi and Codogni, Definitions 3.1–3.2](https://arxiv.org/pdf/2605.26972#page=17).

**Proposed finite bound.** For every $g\ge14$, the 71 standard series are linearly independent over $\mathbb C$. On their span the common kernel of the current tests below is exactly $\mathbb C Z_{0,g}$. In fact one scalar measurement at genus eight already has 71 distinct values on the individual examples. The two conclusions have different strengths. Distinct scalar values alone do not give linear independence.

By the common trivialization of [Carpi and Codogni, Theorem 8.1(2), with $i=0$](https://arxiv.org/pdf/2605.26972#page=47) the same independence holds for the vacuum sections. In particular, using their notation,
$$
\dim H^0(\overline{\mathcal M}_g,\lambda_g^{\otimes12})\ \ge\ 71
\qquad (g\ge14).
$$
Their [Theorem 10.1 and Corollary 10.2](https://arxiv.org/pdf/2605.26972#page=50) already give eventual independence and the lower bound for sufficiently large genus. The contribution offered here is an explicit bound with checkable coefficients. This calculation uses only their common sewing chart. It does not require a first-derivative comparison on an arbitrary one-node family.

## From sewing to a graph

In the construction, $g$ pairs of points on a sphere have parameters $q_1,\ldots,q_g$. At each pair the coefficient of $q_i^n$ inserts a basis of $V_n$ at one end and its dual at the other, summed over the basis. Take powers zero or one. Zero inserts the vacuum. One inserts a current at each end. With no currents every coefficient with a power one vanishes. The all-zero coefficient is 1.

A linear relation of series is a relation of rational functions of the distinct endpoints at each fixed multi-index. We may therefore take successive Laurent coefficients even at collisions outside the original convergence region. Freely varying the points is essential for this operation.

With $B$ the current metric, the part of the current product needed here is
$$
J_a(z)J_b(w)\ \sim\ \frac{B(a,b)}{(z-w)^2}
      +\frac{J_{[a,b]}(w)}{z-w}.
$$
Use the double pole on a single paired current to obtain $d=\dim V_1$. To measure a connected trivalent graph, cut the edges outside a spanning tree. For each cut edge use one pair of currents, so the number of handles used equals the first Betti number $E-V+1$. Pick a final edge of the tree, work inwards from either side and repeatedly take the simple pole of two sibling currents. Keep the second coordinate fixed at each step. This extracts a bracket and discards the double pole. Finish with the double pole of the last two currents. Dual sums reconnect the cut edges. The result contracts $B([a,b],c)$ at all vertices using $B^{-1}$ along edges. The VOA convention for the bilinear form on currents and the vertex order can give a common sign. Fix that sign per measurement so the single pair gives $+d$ and the prisms agree with the trace below.

For disjoint graphs, use separate sets of pairs on the **same sphere**. Finish each set down to the vacuum before doing the next one. The last double pole acts as the identity on all other fields, so these measurements multiply on each individual theory. Each such product defines a linear operation on the series. In particular, on a sum of series we take the sum of the products, never the product of the sums. Additional pairs can always carry weight zero.

## Prisms and the four-lattice example

An $m$-prism consists of two $m$-cycles joined by $m$ matching edges. Its $2m$ vertices and $3m$ edges use $m+1$ handles. The two cycles trace out two copies of the adjoint action. Contracting the matching edges gives
$$
p_m=\sum_{\mathfrak s}\operatorname{Tr}_{\mathfrak s\otimes\mathfrak s}
       \left((K_{\mathfrak s}/k_{\mathfrak s})^m\right),\qquad
K_{\mathfrak s}=\sum_a\operatorname{ad}(t_a)\otimes\operatorname{ad}(t^a).
$$
The sum runs over simple current ideals. The $t_a,t^a$ are dual in the long-root-length-squared-two convention. The current metric is $k_{\mathfrak s}$ times that form, hence each rung contributes $1/k_{\mathfrak s}$. Distinct simple ideals commute and are orthogonal. An abelian summand contributes only to $d$. This is the split Casimir calculation of [Gaberdiel and Volpato, equations (5.25)–(5.31)](https://arxiv.org/pdf/0903.4107#page=27).

The square prism is a cube. The earlier signed example was
$$
G=\frac{21504}{480}(Z_{59}-Z_{58})
 -\left(\frac{13}{31}\right)^2(Z_{69}-Z_{68}).
$$

| Entry | Root system | $d$ | Cube $p_4$ |
|--:|:--|--:|--:|
|59|$A_{11}D_7E_6$|312|12,819,456|
|58|$E_6^4$|312|11,321,856|
|69|$D_{16}E_8$|744|1,043,861,760|
|68|$E_8^3$|744|883,872,000|

Every dimension-only test cancels on $G$. The cube gives $1\,207\,664\,640/31\ne0$. This rejection is independent of the proposed cancellation on special pairs in our earlier trigonal calculation. It makes no assertion that $G$ is itself a partition function.

## Why the matrix proves the bound

Use all nonconstant monomials in $d,p_4,p_5,\ldots$ of cost at most 14, assigning cost 1 to $d$ and $m+1$ to $p_m$. For instance $d^2 p_4 p_6$ has cost 14. The rank computation includes the following exact checks.

| Available handles | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Tests |1|2|3|4|6|9|13|18|24|32|42|55|71|91|
| Rank on the 70 examples |1|2|3|4|6|8|11|15|20|27|35|45|57|70|

The selected matrix $A$ in **matrix.csv** has 70 rows of tests and 70 columns ordered by Schellekens number. Its determinant, with rational entries reduced in the indicated field, satisfies
$$
\det A\equiv742\,906\,609\pmod {1\,000\,000\,007}.
$$
The determinant is also computed exactly by integer elimination. Append the column for Moonshine, which is zero on all these rows, and the all-ones vacuum row. The resulting square matrix is invertible. This proves the assertion. Padding with vacuum pairs proves it for every larger genus.

For the smaller individual test, the column statistic $d+p_7$ has 71 distinct rational values including Moonshine's zero. The seventh trace alone separates cases 1–70, but is zero for both Moonshine and the abelian Leech case.

**How sharp is 14?** The vector in **control13.csv** has rational entries summing to 1 on the 70 nonzero cases. Its signed combination vanishes on all 71 nonconstant monomials of cost at most 13, and $d^{14}$ detects it. Thus no linear combination of these lower-cost tests and the vacuum distinguishes it from Moonshine. General trivalent graphs, other coefficients of the current functions and higher weights are outside this minimality statement.

## What this excludes

At a fixed genus $g\ge14$, let $S_g$ be the span of the 71 standard examples. If the normalized series of a theory with $V_1=0$ lies in $S_g$, it equals Moonshine's at that genus. If a rival first differs at genus $h$, vacuum padding shows it still differs at each genus $g\ge h$. Consequently for every $g\ge\max(14,h)$ the vacuum sections would span at least 72 dimensions including that rival.

The calculation furnishes a way to isolate the open problem. For any proposed series use the 70 measured values and $A^{-1}$ to recover its possible coefficients on entries 1–70. Use its vacuum coefficient to recover the remaining coefficient. Subtract that combination. For a normalized theory with no currents this residual is exactly its difference from Moonshine. The outstanding step is to constrain such residuals by the higher-weight sewing identities. The current measurements vanish automatically on them.
