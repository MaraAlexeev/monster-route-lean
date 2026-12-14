# A two-axis test for the ten-vertex words

Calculation in the reference Moonshine algebra. [Original seven words](../../AxisMoments/LocalSupport.md) · [Character and coloring checks](words/reference.py) · [Exact linear test](words/probe.py) · [Pair tables](words/pair.py)

**Six of the seven words face one common limitation.** Their four eigenvalue lists span at most a line modulo constants. For any of those six, if the four entries differ at all, the word separates the desired constituent from **all three** of its rivals. Whether this happens is equivalent to the nonvanishing of one explicit sum of nine ordinary matrix traces per word. This test uses no fifth-power projector.

The nine traces are on the primary space of dimension 196,883. I have not evaluated their full sum. The seventh word, the pure decagon, can contribute at most one more direction. Thus all the ten-vertex symmetric diagrams together have rank at most **three** on the four rows, counting constants. This leaves open whether they can supply the one particular list prescribed by the tenth moment.

## 1. An operator with a gap

Use the primary product and metric of [AxisConstruction](../../AxisMoments/AxisConstruction.md), with $F_z v=z*v$ and no cubic rescaling. Write $W_1=L,W_2,W_3,W_4$ for the four rows in order of increasing dimension in [LocalSupport](../../AxisMoments/LocalSupport.md). All occur with multiplicity one in $P^{\otimes5}$, all symmetric. They lie in $U\otimes P$, with $U$ the common four-slot constituent. In this note $W_j$ labels a single irreducible. Write $\mathcal H$ for the orbit functions under the uniform probability metric.

Identify $U$ with its copy in $\mathcal H$ by homogeneous quartic evaluation divided by $\sqrt t$, where the [quartic eigenvalue](../../AxisMoments/SchurCheck.md) is

$$
 t=1/51151320973642007838720.
$$

Let $X_i$ denote coordinate multiplication on $\mathcal H$ and $B_i$ its compression to $U$. Consider
$$
 T=\sum_i B_i\otimes F_i\quad\text{on }U\otimes P .
$$
Write $T_j$ for its scalar on $W_j$. Before compression this acts pointwise by $F_x$ at the centered axis $x$. The eigenspaces of this pointwise action are induced from the four eigenspaces of the axis stabilizer $2.B$. Their multiplicities are

| Row | radial $23/12$ | $11/24$ | $-1/24$ | $1/48$ | $T_j$ |
|---|---:|---:|---:|---:|---:|
| $L$ | 1 | 0 | 1 | 0 | $43/48$ |
| $W_2$ | 0 | 1 | 1 | 0 | $[-1/24,11/24]$ |
| $W_3$ | 0 | 0 | 1 | 0 | $-1/24$ |
| $W_4$ | 0 | 0 | 1 | 1 | $[-1/24,1/48]$ |

For the character check, the restrictions of the trivial character and the Baby Monster characters of dimensions 4371 and 96255 to the cover are read using the table's quotient map. Subtract them from the restricted primary character. The remainder has norm one and dimension 96256, and the central involution acts negatively there. The three positive summands match the three positive-sign eigenspaces by their dimensions. Inner products with each restricted $W_j$ give the table by Frobenius reciprocity.

For the first row let $R v=(xv(x))_x$. Then $R^*R=nI$, $n=47/192$, and the radial projector is $RR^*/n$. The squared norm per dimension of the component of $R|_L$ in $U\otimes P$ is $15/128$. This follows from [CommutatorAudit](../../AxisMoments/CommutatorAudit.md), since $U$ and $L$ are the only orbit constituents whose tensor product with $P$ contains $L$. The script also checks it from the two scalar orbit kernels directly. Multiplicity one gives radial proportion $(15/128)/n=45/94$ in the reverse direction. Therefore $T_1=(45/94)(23/12)+(49/94)(-1/24)=43/48$.

## 2. Why a single coefficient suffices

A word with a cherry has a factor $F_{v*v}$. First fix a coloring of the ten leaves with five inputs and five outputs. If both leaves on a cherry have the same color, the map on all four rows vanishes by first occurrence. Otherwise open one cherry by replacing its mixed product with an independent vector $z$. This leaves four inputs, four outputs and $z$. Its compression is in
$$
 \operatorname{Hom}_M(P,U\otimes U),\qquad \dim=2 .
$$
A basis consists of the family $B_i$ and the compression $S_i$ of $F_i$ on one of the four slots. Indeed, closing $S_i$ against $F_i$ on the fifth slot gives the crossing on a pair. The four rows see its common eigenvalue $-7/3$ on $F$. Closing $B_i$ gives the nonconstant table above. In particular both basis elements are nonzero.

Write the opened compression as $aB_i+bS_i$. Closing therefore gives $aT_j-7b/3$ on row $j$. In any forest with a marked $z$, closing creates another forest. By the tree argument in [LocalSupport](../../AxisMoments/LocalSupport.md) its $a$ is zero. This also covers disconnected forests.

Only alternating single leaves need be considered. Suppose the colors of the singles fail to alternate around the cycle, ignoring the cherries. There is a consecutive pair of equal-colored singles with $k\le 2$ cherries between them. Indeed there must be at least two failures around the cycle, and the seven words have at most three cherries. Take the singles to be inputs, transposing if necessary. Cut off that segment at its two ends. Its $k+2$ inputs land in the unique common constituent on those slots and it has $k+2$ outputs counting the cuts. The segment therefore acts by a scalar times the bare wires. For $k>0$ at least one wire passes straight through. For $k=0$ the cycle is opened into a tree. Both cases give common scalars.

There are $2^{m+1}$ surviving colorings with $m$ mixed cherries, all equivalent by symmetry of each cherry and transposition of the map. Full symmetrization averages $\binom{10}5=252$ subsets. Thus if $s_j$ denotes the full word's scalar on row $j$, for $m>0$ we have

$$
 s_j-s_k=\frac{2^{m+1}}{252} a(T_j-T_k).
$$

For the pure decagon this argument still reduces the calculation modulo constants to $2/252$ times the alternating decagon. There is no marked cherry in this case.

## 3. Computing the coefficient from ordinary traces

For each ordered pair of axes, write $x,y$ for their centered vectors. Replace the first cherry by $z$ and use $x,y$ in alternation at the singles. Put $d=x*y$. In the table each letter means a matrix $F$ with that subscript.

| Word | Ordinary trace used at each pair | $2^{m+1}$ |
|---|---|---:|
| ddxxdxx | $\operatorname{tr}(F_zF_dF_xF_yF_dF_xF_y)$ | 16 |
| dxdxdxx | $\operatorname{tr}(F_zF_xF_dF_yF_dF_xF_y)$ | 16 |
| dxdxxxxx | $\operatorname{tr}(F_zF_xF_dF_yF_xF_yF_xF_y)$ | 8 |
| dxxdxxxx | $\operatorname{tr}(F_zF_xF_yF_dF_xF_yF_xF_y)$ | 8 |
| dxxxdxxx | $\operatorname{tr}(F_zF_xF_yF_xF_dF_yF_xF_y)$ | 8 |
| dxxxxxxxx | $\operatorname{tr}(F_zF_xF_yF_xF_yF_xF_yF_xF_y)$ | 4 |

Run [probe.py](words/probe.py) to print nine rational vectors $z_c$. Use one representative of each of the nine pair types $c$. The coefficients are in the centered Norton–Sakuma basis $a_0,a_1,\ldots,a_{n-1}$ in residue order followed by the extra generators as in [McInroy, Table 3](https://www.people.maths.bris.ac.uk/~jm13603/docs/Axial_algebras.pdf#page=22). Use the generating pair $a_0,a_1$, equal in type 1A. The table uses idempotent product and norm-one axes. Here a table vector represents the same linear combination of VOA axes and extra generators, with product doubled and form quartered before centering. The script includes the suborbit weights in $z_c$. Then

$$
 \boxed{\quad a=t^{-1}\sum_c \operatorname{tr}_P(F_{z_c}\cdots) .\quad}
$$

In particular the separation condition is that **this sum is nonzero**. No approximation or threshold is needed.

### Derivation of the test vectors

Identify an equivariant $P$-valued kernel on the orbit square with its values on the nine ordered-pair types. Their total available dimension is $\langle P,\mathcal H^2\rangle=37$. The two axes on each type generate a dihedral algebra fixed by their common stabilizer. After centering these subspaces have dimensions $1,3,2,4,3,5,5,6,8$, as is also verified by the ranks of their Gram matrices. The sum is 37, so they exhaust the spaces for storing the kernel values. This is a statement about the **values** of a trace gradient. It does not restrict the **trace** to these small subspaces.

For the basis calculation use the [degree layers](../../AxisMoments/SchurCheck.md) of $\mathcal H$. Write $H_4$ for the subspace through degree four, omitting just $L$. The equivariant $P$-valued kernels in $H_4\otimes H_4$, $H_4\otimes\mathcal H$ and $\mathcal H\otimes\mathcal H$ have dimensions 34, 35 and 37 by the character checks. Evaluate all metric and cubic forests with one free vector index on two axes with bidegrees $(4,4)$ and $(4,5)$. A rooted tree gives a vector by recursive multiplication. Each closed value on external inputs is obtained by pairing two rooted trees. Multiply those scalar values into the vector at the root. The recursion in [pair.py](words/pair.py) spans these possibilities, discarding dependent values at each step.

* The $(4,4)$ rank is 33. This space is killed by the coefficient $a$ of §2. The coefficient is well-defined on evaluation kernels, because their $U,U$ compression is the original compression times $t$ under the isometry of §1. The kernel given by the actual $B$ family has nonzero coefficient. Hence the 33-dimensional space is precisely the kernel of this test within dimension 34.
* The $(4,5)$ rank is 35. Intersecting it with its transpose gives the entire 34-dimensional space. Transposition sends $a_i$ to $a_{1-i}$ and fixes the extra generators, as follows from the pair tables. The script verifies the intersection dimension directly.

Let $q_U$ be the probability kernel of the projection onto $U$. It is the combination $(R-S/(176/513))/(1024^4 t)$ of the two rows in [SchurCheck](../../AxisMoments/SchurCheck.md). Compute $r$ by projecting $xq_U(x,y)$ onto the line in dimension 34 perpendicular to the 33 forests. Use the weighted product
$$
 [u,v]=\sum_c N_c(u_c,v_c),
$$
with $N_c$ the suborbit sizes. The input kernel is $X_i Q_U$ in coordinate $i$. Its component on $U,U$ is $B_i$, and every component outside $U,U$ is orthogonal to that line. The computation gives
$$
 [r,r]/(N\dim U)=81675/682496,
$$
where $N$ is the orbit size. Therefore $z_c=N_c r_c/[r,r]$ picks out the $B$ coefficient in the orbit kernel. Multiplication by $1/t$ returns the coefficient on the original tensor.

## 4. Reproduction and scope

From the project workspace run

~~~sh
python3 -B Classical/Tests/Cubic/words/probe.py
cd Classical/AxisMoments
python3 -B ../Tests/Cubic/words/reference.py
~~~

The second command uses the existing CTblLib 1.3.11 file as in the [original instructions](../../AxisMoments/README.md#reproducing-the-calculations). All ranks, probes and small-subspace traces use exact rationals. The small-subspace subtotals printed by the second script are diagnostic only. The orthogonal complements of the centered dihedral spaces are invariant under the relevant matrices and contribute additional traces. The subtotals alone give no verdict.

All arguments above use the known orbit and characters. Even a successful word would separate these four reference constituents only. Recovering a projector on the whole fifth symmetric power and transferring its identities to a competing algebra would require further arguments.


**A warning confirmed by an exact control.** The [saved check](words/test.txt) includes the word $zdddd$. Its weighted subtotal restricted to the small centered dihedral spaces is
$$
 -148242409155304567608523/346022454971838750612196749528268800000,
$$
while the genuine weighted sum is **zero**. To check the latter, differentiate the repeated fifth primary trace at $d$ in direction $z$, then divide by five. The repeated trace is
$$
 \operatorname{tr}(F_d^5)=
 \frac{175}{3}(d*d,d*(d*d))+\frac{1075}{9}(d,d)(d,d*d).
$$
The resulting forest test vanishes. Thus even an exact nonzero subtotal can give a false indication of separation.

## 5. Optional sufficient test for the pure decagon

This uses the orbit calculation independently of the six marked tests. Let $D$ be the alternating decagon as an ordered five-input, five-output tensor, and write $D_1$ for its scalar on $L$. In the pair order of the scripts define
$$
 w=(1,-81000,-1913625,14336000,110592000,-244944000,279936000,1003290624,-1161216000).
$$
Then
$$
 D_1=\frac{2^{33}}{1913625}\sum_c w_c\operatorname{tr}_P((F_x F_y)^5).
$$
Indeed $w_c=N_c q_L(c)/\dim L$, where $q_L$ is the orbit kernel of the projection onto $L$ for the uniform probability metric. It is computed by orthogonality to the eight lower orbit tests. Apply the fifth-order evaluation operator and its adjoint on the sides of $D$. Pair the result with $q_L$ and divide by the same pairing for the identity. Multiplicity one gives exactly $D_1$. The denominator in this convention is $\sum_c w_c(x,y)^5=1913625/2^{33}$. The script [reference.py](words/reference.py) checks these integers and the denominator.

If $(\dim L+\dim W_2)|D_1|^2$ exceeds any proved upper bound on the squared Hilbert–Schmidt norm of the separately symmetrized $D$, the pure decagon separates $L$ from every other row. Indeed equality of the eigenvalue on one rival would contribute at least this much to the squared norm, and §2 shows that full symmetrization preserves separation. One immediate bound is the ordered tensor's squared norm
$$
 \operatorname{tr}(K^{10})
 =\frac{265232268652082437908619208372105851598792}{59049},
$$
by gluing the two cycles in order to give the tenth power of the two-wire crossing $K$. This uses its [symmetric](../../AxisMoments/SchurCheck.md) and [skew](../../AxisMoments/SixIndices.md) spectra. The actual nine ambient traces here remain open too.
