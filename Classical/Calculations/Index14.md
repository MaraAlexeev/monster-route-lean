# Controls after the exclusion at thirteen

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research exploratory calculations, 15 December. These controls have exact arithmetic, pending independent review. Assumptions and notation are those of [Exit13](Exit13.md) and [TriAudit](TriAudit.md).

## Three formal controls at fourteen

For a diagonal block test on the cubic let $t_i$ be real scalars, $N_i$ the block sizes and $Z_{ijk}$ the full ordered triple masses of [ThirteenPI](ThirteenPI.md), restoring the maximizing line. Put $M=\sum Z_{ijk}t_i t_j$, $P=\sum N_i t_i$, $Q=\sum N_i z_i t_i$, $R=\sum N_i t_i^2$. The verified operator spectrum there gives
$$
 -\frac{44}{3}R+\frac{304}{3\cdot1938}P^2
 \le M \le
 \frac{32}{3}R+\frac{76}{1938}P^2-\frac{19}{65}Q^2 .
$$
For the left inequality keep only the scalar component of the test matrix, then apply the bottom eigenvalue on its orthogonal complement. For the right see ThirteenPI. All ordered masses, including the terms with two equal indices, count with their actual multiplicities.

[Exact controls](index14.py) uses the same row equations and both fusion filters as [ThresholdRows](ThresholdRows.md) now with $n=14$. The transverse labels with nonzero multiplicity in each example are $-6,-4,-2,2,4,6,8,10,12$. All three examples have nonnegative masses, integral dimensions, the five traces and all six row equations. Positive masses use occupied labels.

| Dimensions in label order | Upper | Lower |
|---|---|---|
| 31, 5, 57, 233, 114, 1029, 320, 30, 118 | fails already on label 4 | fails |
| 18, 49, 23, 121, 422, 735, 424, 35, 110 | passes | fails |
| 26, 24, 37, 219, 184, 945, 360, 25, 117 | passes | passes |

The third example has 40 positive unordered triple masses. Fixing column 75 at 300 leaves a unique solution on this support. Both matrix inequalities hold for every test vector, checked by rational Schur complements. Their ranks are seven and eight on the ten blocks. These numbers do not provide a cubic. They show the loss of information when individual tensor entries are aggregated. To test a genuinely stronger condition introduce vectors $v_i$ representing the partial traces $(T_w,P_i)$ as linear forms on $w$. They lie in the sum of blocks $a$ permitted by the triples $(a,i,i)$. Require $\sum_i v_i=0$ and $\sum_i z_i v_i=(260/3)y$. On block $a$ bound the squared norm by $N_i Z_{aii}$. The residual orthogonal to both the scalar and the $T$ span has eigenvalues $-2/9,32/3$ for $F$. Control both sides with the full Gram matrix of the $v_i$ and the dimensions of the surviving blocks.

## Another set of labels beyond the cubic

There is a uniform version of [OtherRows §2](OtherRows.md) even when the 833-dimensional grading is unavailable. Put $A=X\cap\ker L_p$ of dimension 2,432 and let $h$ be an energy of $r$ on $A$. Its charge is $c=9(n-3)(n+4)/(5(n-1)(n+2))$. The residual stresses $R_{n+1},R_{n-1}$ act on $A$ by
$$
        \frac{n-1}{3(n+1)}L_r,\qquad \frac{n+2}{3n}L_r
$$
respectively. Substitute the two values of $t$ in that section. Hence a common Kac label $k$ obeys $k^2=1+4(n-1)(n+2)h/3$. All $k$ have the same parity by the Klein four argument and both tables apply.

Subtract the $Y$ contributions $119c,7c(1+c)$ from the first two $X$ moments using the mixed moments with $p$ and the fact that $r$ kills $v$. This gives
$$
 \sum k^2=128(3n^2+3n-17),\qquad
 \sum k^4=32(3n^4+6n^3-33n^2-36n+76).
$$
The immediate divisibilities for all-even or all-odd labels through these two moments do not pick out a unique distribution. The third moment of $h$ on $A$ can be found from the full third trace and the labeled $Y$ spectrum in each proposed solution. A stronger test should couple these spectra through products rather than treat them separately.

For the last example in the table the sums of $k^{0}, k^2,k^4,k^6$ on $A$ are $2432,78464,3994112,281298944$. Even this extra moment admits both parities. Formal solutions of the four sums are

| Kac numbers | multiplicities |
|---|---|
| 2, 4, 6, 8, 18 | 498, 672, 556, 704, 2 |
| 1, 3, 5, 7, 11, 19 | 686, 207, 20, 1512, 5, 2 |

This test has not required the simultaneous products with these extra states. The two parity options here refer only to the moment system.
