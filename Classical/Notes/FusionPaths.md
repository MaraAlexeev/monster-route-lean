# A finite comparison for arbitrarily large diagrams

[Overview](../FirstDirection.md) · [The one-ended test](OneEnd.md) · [Exact character calculation](../AxisMoments/fusion_depth.py)

**Conditional proposal · 13 December 2026.** This identifies sufficient data for a comparison at all diagram sizes. Constructing those data on an arbitrary candidate remains open.

## How many factors are needed to see every representation?

Let $P$ be the complexification of the positive real primary representation of the known Monster. Use the Hermitian metrics from the compact form. Join irreducible labels $i,j$ with multiplicity $\dim\operatorname{Hom}_{\mathbb M}(U_j,U_i\otimes P)$. The operation is ordinary tensor product of group representations. The [calculation](../AxisMoments/fusion_depth.py) uses the [GAP Character Table Library](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html), release 1.3.11, and checks all scalar products and dimensions. For irrational entries it averages the entire product over Galois conjugates since the final scalar products are integers.

| First power $r$ containing a label | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| New labels | 1 | 1 | 4 | 8 | 19 | 40 | 85 | 32 | 4 |

These total 194. In the table's numbering the last four are 16, 17, 26 and 27. Each has just one neighbor, with multiplicity one, respectively 55, 56, 107 and 108, all at depth seven. For every edge the sum of the two depths plus one is thus at most 16. The script gives 8,388,690 oriented transitions counted with multiplicity.

## A norm argument for the transition rules

Choose a unitary decomposition of each $U_i\otimes P$ into the $U_j$, by orthogonal isometries $T_{ij,a}:U_j\to U_i\otimes P$ indexed by the copies $a$. Fix the trivial label to be the scalar line and identify its outgoing edge with the identity on $P$. Represent each $U_i$ inside its first tensor power $P^{\otimes r_i}$, so a single transition, extended by zero, needs at most 16 tensor slots. This bound concerns the maps. Writing them in multiplications could cost much more.

Suppose the candidate has a positive real form, satisfies the [first four mixed traces](PowerDescent.md#1-how-to-distinguish-one-copy) and admits spaces with those dimensions and such complete orthogonal decompositions, with the same labels and multiplicities. No group action is assumed on it. Write $\mu$ for primary multiplication and $b$ for the bilinear metric, regarded as a complex-linear cap on the complexified pair. Require the following scalar tests to agree with the reference.

For each start label $i$, a two-step path through $j$ to $k$ gives an isometry

$$
D=(T_{ij,a}\otimes I)T_{jk,b'}:U_k\longrightarrow U_i\otimes P\otimes P .
$$

Compare the traces of $T_{ik,c}^*(I\otimes\mu)D$ for every one-step path to that same $k$. For the cap, compare the trace of $(I\otimes b)D$ when $k=i$. The full operations have the same squared Hilbert–Schmidt norms on both sides. For $d=\dim P$ the cap has squared norm $d$, and multiplication has squared norm $\sum_\ell\operatorname{tr}(F_{e_\ell}^2)=13858d/3$ by the second mixed trace, where $F_x$ denotes multiplication by $x$. Tensoring with the identity on $U_i$ multiplies both by $\dim U_i$.

In the reference each block between different irreducible labels vanishes by equivariance. On matching labels it is scalar by Schur's lemma. The scalar is exactly the indicated trace divided by the dimension of the label. In the candidate these same traces give the orthogonal projections of the blocks onto the scalar identities. Sum the squared norms of those projections over the complete path decompositions. The sum equals the full reference squared norm and hence the full candidate squared norm. Positivity leaves zero residual, both on and off the matching labels. This gives identical block rules. Taking adjoints gives the reversed operations.

## Why crossings cause no additional condition

The planar operation $(I\otimes\mu)(\mu^*\otimes I)$ is $K=\sum_i F_{e_i}\otimes F_{e_i}$ by symmetry of the real cubic. Under the [first four mixed traces](PowerDescent.md#1-how-to-distinguish-one-copy), the possible eigenvalues on symmetric pairs are $13858/3,899,155/3,-7/3$, and on skew pairs $845/3,-1/3$. The lists do not intersect. Interpolate a polynomial equal to $1$ on the first list and $-1$ on the second. Applied to $K$ it gives the swap. The same polynomial works on both spaces.

Slice any diagram into cups, caps, products, reversed products and identities, with crossings replaced as above. Read tensor powers from the left along paths. For a local move following a prefix ending at $i$, apply its block rule. A scalar identity between matching labels extends by identity along every suffix, so arbitrary neighboring positions are allowed. All closed values agree. An output with one open wire vanishes because the empty path starts at the trivial label and the one-step path ends at the distinct primary label.

## A counting obstruction

One cannot span all the 15- and 16-index reference invariants by diagrams of cost at most 18, the range where comparing squared norms through 36 works directly. For $k$ labeled free ends an upper bound on the number of diagram shapes available at that cost, after removing scalar factors, is

$$
\sum_{\substack{0\le v\le18\\v+k\ \mathrm{even}}}
 \frac{(3v+k-1)!!}{3^v v!}.
$$

Remove closed components since they only multiply the result by numbers. Count pairings of labeled ports, then quotient by relabeling the $v$ vertices and their three slots. An automorphism fixing every external label has at most two choices at each new vertex when exploring its component from an external end. Thus its group has size at most $2^v$ and each orbit has at least $3^v v!$ elements.

| Free ends | Upper bound on available shapes | Required invariant dimension exceeds |
|---|---:|---:|
| 15 | $1.605\cdot10^{23}$ | $3.20\cdot10^{25}$ |
| 16 | $1.373\cdot10^{25}$ | $6.30\cdot10^{30}$ |

The smaller problem is to construct only the transition isometries and prove the two families of scalar equalities. Whether the multiplication laws force these data is open. To reproduce the character and counting tests, run the linked script from the same directory containing the character table as in the [one-ended calculation](OneEnd.md#reproduction).
