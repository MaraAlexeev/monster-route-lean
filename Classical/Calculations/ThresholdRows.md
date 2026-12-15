# Two further exclusions and a unique sparse solution

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Local classical calculation for review, 15 December. Assume the setting and deductions of [TriAudit](TriAudit.md), [the first threshold review](ThresholdReview.md) and [the six row identities](MarkedCheck.md). In particular there is a real tricritical stress, hence a real Ising vector and a chosen peak line. Write $B$ for the maximum of the resulting cubic on the real 1,938-dimensional unit sphere.

**Proposed improvement. If $B^2>108/85$, the theory is Moonshine under these inputs.** Equivalently it suffices to find just one unit vector with absolute cubic value above $\sqrt{108/85}\approx1.127204$. This tightens the previous $529/405$ bound for the square. Neither a tricritical stress nor this cubic bound has been forced.

The useful distinction is between the squared entries of one multiplication and the entries of all the multiplications at once. The same triple of eigenspaces occurs in three rows with the same sum of squares. Linear identities on different rows can then give incompatible totals. In the first case left open by this calculation, the equations force **exactly five occupied eigenvalues and eleven nonzero triple masses**. This is a formal solution. No choice of an actual cubic has been shown to realize it.

## Exact finite test

Suppose recognition fails. In the indicated range the two auxiliary stresses in TriAudit exist and give an integer $n\ge4$ with
$$
 B^2=\frac{32}{27}+\frac{392}{27(n-3)(n+4)} .
$$
The earlier proof removes indices through ten. The claimed bound leaves only eleven and twelve. Test also thirteen at equality. Here is a reproducible construction of the certificates in [threshold_rows.py](threshold_rows.py). Only Python standard-library rational arithmetic is needed.

1. Let $U=8n+4$, $Z=54(n-3)(n+4)$, and $W_a=7a-3n+2$. Then $B=U/\sqrt Z$ and transverse eigenvalues are $z_a=W_a/\sqrt Z$ for integers $a\equiv n\bmod2$ in $[-(5n+6)/7,n]$, omitting $0,-1$. Use the six label moments of TriAudit §4, including dimension. At these indices the lower bound and parity imply $a\ge 2-n$.

2. For each of $j=n-1,n+1$ a triple $a,b,c$ must satisfy either $a+b+c=j-1$ **or** the ordinary Virasoro fusion condition of TriAudit §5. Keep both exceptions in their respective tests. The Kac representatives for $a>0$ are $(j-a,j-a)$ except for $a=j+1$, where the vacuum works. For $a<0$ they are $(-a,-a-1)$. They have absolute Kac number $|j-a|$. In applying the fusion inequalities it suffices to try the listed triple and its first-label reflection since reflecting any two labels preserves fusion.
3. For a fixed $a$, let brackets be the ordered-pair averages of MarkedCheck, weighted by the symmetric nonnegative triple masses $X_{abc}$ and divided by $N_a$, its multiplicity. Rewrite the six equations as averages of
$$
  1,\quad b+c,\quad b^2+c^2,\quad (b-c)^2,\quad
       (b-c)^2(b+c),\quad (b-c)^2(b+c)^2.
$$
For the first three use $R=[1]_a$, $M=\sqrt Z[z_b]_a$ and $H=[h_{z_b}]_a$. Since $D=4+15B^2$, we have
$$
 [W_b^2]_a=\big(Z(DH-8R/5)-3UM\big)/18 .
$$
Shift and scale back from $W_b$ to $b$ and double the first and second moments for the two entries of the ordered pair. For the other three use
$$
 \sqrt Z D(h_{z_b}-h_{z_c})
  =(126(b+c)-84(n-1))(z_b-z_c).
$$
This identity is valid also for $b=c$. It gives the last three moments by expanding the affine expression in $b+c$ and using $L,K,J$ of MarkedCheck in that order.

4. First remove impossible rows. Weight the possible sums $t=b+c$ on unequal pairs by $(b-c)^2 X_{abc}$. Their zeroth through second moments are prescribed up to a common positive factor. Require a nonnegative mass and variance, mean within the available range, and the correct signs of the averages of $(t-r)(t-s)$ for adjacent support points and for the two extreme points. Repeat on surviving rows. Division is only needed for a row assumed occupied.
5. Multiply through by $N_a$ and assemble one system $A v=d$ with columns for unordered triple masses followed by multiplicities. Use a factor of two when the two remaining labels differ, regardless of the first label. The last six rows are the moments. All other right-hand sides vanish. No integrality is needed.

| Index | Remaining labels | Allowed triples | Positive coefficients of a contradiction |
|---|---|---:|---:|
| 11 | $-7,-5,-3,1,3,5,7,9$ | 46 | 16 |
| 12 | $-8,-6,-4,-2,2,4,6,8,10$ | 63 | 27 |

In each case the script supplies a set of zero columns in lexicographic numbering from zero. Solve $d^T y=-1$ and $(A^Ty)_i=0$ on these columns by ordinary rational elimination with free coordinates set to zero. The script checks the resulting vector on **every** column. All coefficients $A^T y$ are nonnegative. Thus $-1=y^Td=(A^Ty)^T v\ge0$, impossible. Numerical searches were used to find suitable sets of zero columns. The certificates do not rely on numerical accuracy.

## Where the aggregate obstruction ends

At $n=13$ the nonzero multiplicities must be
$$
 (N_{-5},N_1,N_5,N_7,N_{11})=(51,238,918,595,135).
$$

| Triple | Squared mass |
|---|---:|
| $(-5,-5,11)$ | 63 |
| $(-5,5,5)$ | $3332/5$ |
| $(-5,5,11)$ | 952 |
| $(-5,7,7)$ | 1666 |
| $(1,1,11)$ | 1960 |
| $(1,5,7)$ | 8330 |
| $(5,5,5)$ | $186592/5$ |
| $(5,5,11)$ | 4508 |
| $(5,7,7)$ | 13328 |
| $(7,7,11)$ | 2450 |
| $(11,11,11)$ | $13055/17$ |

All unspecified masses are zero. The exact script checks the solution against the full system. The solution is unique among nonnegative real solutions. For the second certificate in the script, choose a row combination orthogonal to the 16 displayed columns, with the prescribed values on another 35 columns. It pairs to zero with the right side and strictly positively with every one of the 78 omitted columns. Their entries must therefore vanish. The remaining 16 columns have full rank. See [independent check](ThresholdRowsAudit.md).

As a result, negating the spaces at labels 1 and 7 preserves the actual cubic whenever equality occurs. Every positive transverse triple has an even number of such slots. Terms involving the maximizing line obey the same rule by stationarity and diagonalization. The number negated is $238+595=833$. See [the follow-up on this grading](ThirteenPI.md).

The linear calculation gives no construction of an actual tensor. Any further exclusion needs more than the aggregate test above. The [subsequent argument](Exit13.md) uses the grading and another part of the algebra to rule out equality under failure of recognition. The initial proof must also address the possibility that $B$ is below the range of this discrete calculation. For instance the separate formal $B=1$ example in MarkedCheck does not even give the two auxiliary stresses used here.
