# Why eight directions require exactly 240 momenta

[Overview](../ThreeIsingSigns.md) · [The minimum of three](ThreeSignProof.md) · [The icosahedron test](IcosahedronTest.md) · [Exact checks](three_signs.py)

**AI-generated classical proof for review · 12 December 2026.** This is a proposed short derivation of a familiar geometry. [Shimakura, Theorem 2.3](https://msp.org/pjm/2012/258-2/pjm-v258-n2-p11-p.pdf#page=2) classifies Ising vectors in the inversion-fixed algebra of a rootless even lattice. [Yamauchi, equation (5.2)](https://arxiv.org/pdf/1206.3380#page=20) records the two current multiplicities there. Here we work with real quasiprimary Ising vectors in the full unitary lattice theory. We allow phases and derive the geometry directly from multiplication and two moments. No claim of priority.

## The claim

Let $L$ be a positive definite even lattice without vectors of squared length two. Suppose an Ising sign in $V_L$ moves some current. Its negative current space has dimension eight. The momenta with nonzero coefficients in its Ising vector are exactly the 240 shortest vectors of a copy of $\sqrt2 E_8$. Each coefficient has modulus $1/32$.

The argument has two inequalities. Multiplication prevents too much weight on a single momentum. Geometry requires a certain probability of sampling the same line twice. Equality in both determines the configuration.

## 1. The coefficients

Use Hermitian currents with unit two-point functions. The real Euclidean space of currents is $L\otimes\mathbb R$. The only weight-two states are quadratic oscillators, derivatives of currents and exponentials with squared momentum four. A quasiprimary has no derivative term, since applying $L(1)$ maps that term injectively to currents and kills the others. Write

$$
e=Q_A+\sum_{\alpha} b_\alpha E_{\sqrt2\alpha},
\qquad Q_A=\tfrac12\sum_{i,j} A_{ij}a_i(-1)a_j(-1)\mathbf1,
\qquad \|\alpha\|^2=2 .
$$

Here $A$ is real symmetric. Use unit momentum states with opposite states adjoint, so $|b_{-\alpha}|=|b_\alpha|$. Products may carry cocycle phases of modulus one. The matrix of $e_1$ on currents is $A$. By [the current trace calculation](ThreeSignProof.md#4-why-eight-current-directions) and the assumption that the sign acts nontrivially, $A=P/16$ for an orthogonal projection $P$ of rank eight.

The quadratic part of $e_1e=2e$ gives

$$
\sum_\alpha |b_\alpha|^2\alpha\alpha^t=A-A^2=\tfrac{15}{256}P.
$$

Indeed $Q_A$ multiplying itself gives $Q_{2A^2}$. In the opposite momentum product at $p=\sqrt2\alpha$ the second-order pole contributes $p(-1)^2/2$ and a derivative term which cancels with the opposite ordering. Thus the sum runs over both signs. Every supported momentum lies in the range of $P$, by testing on the kernel. Taking traces gives

$$
B=\sum_\alpha |b_\alpha|^2=15/64.
$$

On a supported exponential the quadratic contribution from one ordering is $\frac12p^t A p=1/8$. Subtract both orderings from 2. For an output $\alpha$, the remaining inputs $\beta,\gamma$ satisfy $\beta+\gamma=\alpha$ and $\beta\cdot\alpha=1$. Applying the triangle inequality and averaging the two input squares gives

$$
\tfrac74|b_\alpha|
\le \sum_{\beta+\gamma=\alpha}|b_\beta b_\gamma|
\le \sum_{\beta\cdot\alpha=1}|b_\beta|^2
\le \tfrac{15}{256}-4|b_\alpha|^2.
$$

For the last step evaluate the matrix identity on $\alpha$ and halve by antipodal symmetry. The term $\beta=\alpha$ spends $4|b_\alpha|^2$ of the positive half. Other possible inner products such as $1/2$ only reduce what remains. The positive root of this quadratic bound is $1/32$.

## 2. The collision probability

Choose $X,Y$ independently from the supported $\alpha$ with probabilities $p_\alpha=|b_\alpha|^2/B$. Every atom has probability at most $1/240$. Write $t=X\cdot Y$. In the eight-dimensional support $\mathbb E(XX^t)=I/4$, hence

$$
\mathbb E t^2=1/2,\qquad \mathbb E t^4\ge 3/5 .
$$

For the second inequality put $T=\mathbb E X^{\otimes4}$ and average $T$ over rotations. This is an orthogonal projection. Its squared norm is the fourth inner-product moment of two independent uniform points on the sphere of radius $\sqrt2$, namely $3\cdot16/(8\cdot10)$. Indeed the fourth moment tensor of the uniform point is a multiple of the sum of the three pairings of four indices. Tracing twice determines the multiple. Before projection the squared norm was $\mathbb E t^4$.

Off a common line, $|t|\le1$ since both nonzero lattice vectors $\sqrt2(X\pm Y)$ have squared length at least four. On a common line $t=\pm2$. Consequently

$$
\tfrac1{10}\le\mathbb E(t^4-t^2)
\le 12\Pr(Y=\pm X)
=24\sum_\alpha p_\alpha^2
\le\tfrac1{10}.
$$

Every inequality is an equality. All positive probabilities are $1/240$. All off-line inner products are $0,\pm1$.

The supported vectors therefore generate an even integral lattice of rank eight spanned by roots. By the simply laced root system classification the only possibility with at least 240 roots is $E_8$. For comparison the irreducible counts in types $A_n,D_n,E_6,E_7,E_8$ are $n(n+1),2n(n-1),72,126,240$ and the counts add across components. The support exhausts the roots. Rescaling gives $\sqrt2 E_8$ in $L$.

## 3. Phases and the three copies

On this sublattice all pairings are even and squared lengths are divisible by four. Choose a splitting of its lattice cocycle, possible because the commutator is trivial on a free abelian group. In this normalization $b_{-\alpha}=\overline{b_\alpha}$. Equality in the triangle inequality gives

$$
u_\beta u_\gamma=u_{\beta+\gamma},\qquad u_\alpha=32b_\alpha
$$

whenever all three are roots. Every positive nonsimple root can be reduced by a simple root, so the phases agree with the character specified on the simple roots. It extends to the ambient lattice by taking roots in the circle group in a Smith basis. Thus a torus rotation removes the phases. The resulting vector is the standard one of [Lam, Yamada and Yamauchi, equation (3.12) and Lemma 4.1](https://arxiv.org/pdf/math/0403010#page=7).

At equality in the [three-sign bound](ThreeSignProof.md#5-when-the-minimum-determines-the-monster), the three supports are orthogonal. Their direct sum $M=(\sqrt2 E_8)^3$ has index $2^{12}$ in the unimodular lattice. The phases can be removed simultaneously by first choosing the character on $M$. This explains why independent Ising stresses emerge at the optimum even if commutation was not imposed.

## 4. A separate check on the geometry

There is a short way to see why two of these orthogonal pieces cannot by themselves give a rootless unimodular theory. Write $D=(\sqrt2 E_8)^*/\sqrt2 E_8$. It is an eight-dimensional split quadratic space over $\mathbb F_2$. The quadratic form is the squared length of a representative modulo two. Nonzero singular classes have minimum squared length two, nonsingular classes have minimum one. See [Shimakura, §3.4 and Lemma 3.9](https://arxiv.org/pdf/1009.4752#page=17).

Any gluing subgroup inside $D^2$ producing a rootless even lattice projects injectively to either block. A single supported nonzero class would have to be singular and produce a root. In addition, two nonsingular entries would produce a root, so each projection is totally singular. Its dimension is at most four. Unimodularity would require eight.

In a rootless unimodular lattice of rank $n$ containing the pair, let $d$ be the dimension of the actual glue in their rational span. The primitive closure has discriminant group of dimension $16-2d$ by taking the orthogonal quotient of the glue. Its orthogonal complement has the same discriminant group by unimodularity, so

$$
n-16\ge16-2d,\qquad d\le4.
$$

At rank 24 the pair therefore has maximal glue and its complement $B'$ has rank eight and elementary discriminant group of order $2^8$. This implies $(B')^*=B'/2$. Since the opposite discriminant form has integral norms, $B'/\sqrt2$ is even unimodular, hence $E_8$. **Two perpendicular pieces force the third at rank 24.**

For a construction in three blocks write $D=F\oplus F^*$ with $F=\mathbb F_2^4$ and quadratic form $q(x,y)=x\cdot y$. Use the words

$$
((x_1,y),(x_2,y),(x_1+x_2,y)).
$$

They form a totally singular space of dimension twelve. A nonzero word with $y=0$ has at least two singular entries. For $y\ne0$ all three entries are nonzero with an even number nonsingular. In either case the minimum squared length is at least four. This is the [Lepowsky–Meurman construction as presented by Shimakura](https://arxiv.org/pdf/1009.4752#page=17). The [script](three_signs.py) checks every word. With four blocks the same rule, common $y$ and zero sum of the $x_i$, still works. Thus pairwise maximal gluing alone does not select 24.
