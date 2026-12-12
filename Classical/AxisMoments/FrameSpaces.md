# What the 852 dimensions cannot detect

[Why the tables can be exchanged](FrameSymmetries.md) · [The lattice and code](LeechFromProducts.md) · [Overview](FirstCoordinateSearch.md)

**AI-generated classical argument for review · 12 December 2026.** Use the same hypotheses and notation as [the frame argument](FrameSymmetries.md). All groups below act on real weight two. We compute images there, so we need no theorem about generation of the VOA. Every generator we exhibit comes from a genuine VOA automorphism.

Two ways to exchange coordinate systems can agree on every coordinate product and still differ on 98,304 states. We calculate all the symmetries invisible on the three tables. We also show why a group of commuting sign changes on the tables cannot be lifted to a commuting group on all states.

For comparison, [Seysen's account of Conway's construction, §§1–4 and 8](https://arxiv.org/pdf/2002.10921) describes the classical groups of shapes $2_+^{1+24}.\mathrm{Co}_1$ and $2^{2+11+22}.(M_{24}\times S_3)$. Here we fix all 24 positions individually. The aim is to derive the powers of two and the exchange from the table and the Ising actions. We make no claim to a new subgroup of the Monster.

## 1. Three orthogonal sets of lines and three bases at equal angles

For an odd label the exceptional position $k$ is where its numerator has absolute value three. At each $k$ the three tables give three sets of 2,048 orthogonal common lines. The [inner-product calculation](FrameSymmetries.md#5-a-tetrahedron-in-the-symmetry-group) applies to any two such labels from different tables at the same position. They are perpendicular. The three sets exhaust the 6,144 dimensions with energy $9/16$ at $k$.

The remaining common lines, apart from the bisectors in the 852 dimensions, have numerators supported on octads, the eight-element words of the [code](LeechFromProducts.md#2-the-binary-code-in-a-shared-frame). For a fixed octad the entries are $\pm2$ with an even number of minus signs by the lattice congruence. All these possibilities occur by the exact lattice description and the count of shortest vectors. Opposite signs give the same line, leaving 64 lines. They span the joint space of energy $1/4$ on the octad and zero elsewhere. Indeed the changing patterns and the matrix table have no such weights. The same applies in each of the other two tables.

For unit vectors $m,n$ on lines from different tables in this space, the comparison of §5 of the frame argument gives

$$
(a_\pm,b_+)=\frac{8}{8\cdot8^2}\pm\frac{(m,n)}8 .
$$

Here each label has eight squared coordinates equal to $1/8$. The Ising vectors are distinct since their matrix projections include different off-diagonal components, and the fractional-energy lines are perpendicular to all three tables. Only $0+32$ on [Sakuma's list](https://arxiv.org/pdf/math/0608709#page=14) gives the required sum in units of $1/1024$. Thus $|(m,n)|=1/8$. We have three mutually unbiased orthonormal bases in each of these spaces. The overall count is

$$
196884=852+759\cdot64+3\cdot24\cdot2048 .
$$

## 2. The group fixing one table pointwise

Use $X$ and index its common lines by shortest vectors $\gamma=2u$ up to sign in the [even unimodular lattice $L$](LeechFromProducts.md#2-the-binary-code-in-a-shared-frame). Fix a sign for each unit vector $m_u$. Let $t_\gamma$ be the restriction of the corresponding positive-choice Ising involution in [§1](FrameSymmetries.md#1-a-sign-change-with-a-calculable-effect). Write $W$ for the 98,304 dimensions perpendicular to $X$ and its common lines.

The product of the two involutions from a single line is the same operator $z_X$ for all lines. It acts as $+1$ on $X$ and the common lines and $-1$ on $W$, by the two Ising energies. The rule on common lines is $(-1)^{(\gamma,\lambda)}$. Conjugating a second involution therefore gives

$$
[t_\gamma,t_\lambda]=z_X^{(\gamma,\lambda)} .
$$

This uses only the sign of $m_{\lambda/2}$, since $e_{\lambda/2}$ is fixed. On weight two the involution is a spectral function of multiplication by its Ising vector, so conjugation is valid even for a product-preserving isometry of weight two.

Choose 24 shortest vectors whose classes form a basis of $L/2L$. This is possible since they generate $L$. The induced pairing is alternating and nondegenerate by evenness and unimodularity. The 24 involutions generate a group $P$. It contains $z_X$ by the commutator formula, and every word has a normal form consisting of an ordered product of distinct generators times a power of $z_X$. These $2^{25}$ forms are distinct. The action on the common lines detects the class in $L/2L$ by nondegeneracy and the action on $W$ detects the remaining central sign. In particular $P$ is an extraspecial group, with center and commutator subgroup both $\langle z_X\rangle$. The square of a lift of $\lambda$ is

$$
z_X^{\,(\lambda,\lambda)/2}.
$$

Indeed this is true on the chosen basis of norm-four vectors, and both quadratic rules have the same polarization.

**Why this is the full pointwise stabilizer of $X$.** Take any product-preserving isometry $g$ fixing $X$ pointwise. It preserves the common lines individually by their distinct matrix characters. Its conjugation on the 24 chosen generators is therefore specified by 24 bits, since each may be multiplied by $z_X$. The pairing realizes any 24 bits by conjugation with some $p\in P$. Then $h=p^{-1}g$ centralizes $P$.

Split $W$ into the 24 joint spaces $W_i$ of dimension 4,096, according to the position of energy $9/16$. Each is preserved by $h$ and $P$. On each, the $2^{24}$ ordered products of generators give nonzero matrices with distinct characters under conjugation by $P$, since $z_X$ acts as minus one. They are linearly independent and $4096^2=2^{24}$. Hence they span the entire matrix space and $h$ acts by a scalar sign on each $W_i$.

All signs agree. In the [projection formula](OptimalQuadrics.md#2-a-local-estimate-even-at-singular-points), the operator $\phi(X_{ij})$ squares to the sum of the projections to $W_i,W_j$, and interchanges these spaces. The latter follows by polarizing the square identity with each diagonal unit, giving $P_i\phi(X_{ij})+\phi(X_{ij})P_i=\phi(X_{ij})$ and likewise for $P_j$. Since $h$ commutes with the off-diagonal multiplications, its scalar is the same throughout $W$.

Finally $h$ cannot negate **any** common-line vector. That would conjugate its Ising involution to the other choice, which differs by a minus sign throughout $W$, whereas a scalar on $W$ leaves the restriction unchanged under conjugation. Thus $h$ fixes all common lines and is either $1$ or $z_X$. This proves the assertion.

## 3. The kernel and an obstruction to commuting lifts

Let $K$ fix all 852 dimensions pointwise. By §2 it is contained in $P$. Within $P$ we need only fix the bisector lines pointwise, since their vectors are the normalized sums and differences of the other two tables' edges. Thus $K$ is the inverse image of the perpendicular of the span of the bisector classes in $L/2L$.

The bisectors generate $D=\sqrt2 D_{24}$, where $D_{24}$ consists of integer vectors of even sum. Its index in $L$ is $2^{13}$. Adding $2L$ enlarges $D$ by a factor of two. Indeed twice every even numerator lies in $D$ by the sum congruence, while twice an odd numerator does not and all such doubles agree modulo $D$. Hence $(D+2L)/2L$ has dimension $24-13+1=12$. Its pairings are even and its norms divisible by four. This space equals its perpendicular, and the square formula of §2 proves

$$
K\cong(\mathbb Z/2)^{13}.
$$

Therefore the image on weight two of the pointwise frame stabilizer has order $2^{13}\cdot 2^{22}\cdot6$ by [the table calculation](FrameSymmetries.md#4-exactly-which-signs-extend). The lower bounds use actual VOA automorphisms, and the upper bounds apply to real product-preserving isometries.

**Do the $2^{22}$ signs on the tables have commuting lifts?** Choose two distinct overlapping octads $b,c$. They exist since there are 759 octads on 24 positions. Take any lifts $h,g$ of the signs $(0,b,b)$ and $(c,0,c)$, respectively. The first belongs to $P$ and acts on $X$ common lines by the parity character of some $\lambda=a/\sqrt8$ in $L/2L$.

On the two bisectors at each pair of positions this character has exponents $(a_i\pm a_j)/2$. The two signs must agree, forcing every $a_i$ even. The signs on all pairs then say that $(a/2)\bmod 2$ equals $b$ up to complement. The second lift acts on $X$ by the coordinate reflection $S_c$, so permutes the common lines by $S_c$, with possible signs on their vectors. Consequently the commutator acts on those lines by the character of

$$
\lambda-S_c\lambda \pmod{2L}.
$$

This class is nonzero. Otherwise $(\lambda-S_c\lambda)/2$ would lie in $L$. Its numerator is $a$ restricted to $c$, zero elsewhere. The binary code test for even numerators would put $b\cap c$ or $c\setminus b$ in $C$. Both have weight strictly between zero and eight. This contradicts minimum distance eight.

The commutator is detected on some shortest line by unimodularity and shortest generation. Thus **no pair of lifts of these commuting signs can commute**, even on weight two. The extension over the sign subgroup does not split. This obstruction coexists with the genuine $S_3$ lifting the permutations.

## 4. A three-way intersection measures the failure to commute

There is a more explicit test for the commutator above. On the whole 64-space associated with any octad $d$ the commutator acts by

$$
\boxed{(-1)^{|b\cap c\cap d|}} .
$$

Indeed, pair $\lambda-S_c\lambda$ with a shortest numerator supported on $d$, with arbitrary allowed signs. In the pairing the entries on $c\cap d$ contribute $\pm a_i/2$. Modulo two this sums to the indicated intersection parity. Complementing $b$ changes the count by an even number by self-orthogonality. This also explains why the result is independent of the lifts.

For a concrete example the [script](square_zero.py) gives the following octads in its numbering.

$$
\begin{aligned}
 b&=\{1,3,6,9,10,11,12,13\},\\
 c&=\{1,2,3,4,6,7,9,14\},\\
 d&=\{2,3,4,5,7,8,10,15\}.
\end{aligned}
$$

Their pairwise intersections are all even. The triple intersection is $\{3\}$. Performing the two sign operations in opposite orders therefore gives opposite results on all 64 dimensions for $d$.

This parity defines an alternating trilinear form on $\overline C$. It has zero radical. If a nonzero class $b$ were in the radical, then $b\cap c$ would be perpendicular to all of $C$ for every $c\in C$, hence would lie in $C$ by self-duality. Choose $b$ of weight at most 12 by complementing. The two codewords $b\cap c$ and $b\setminus c$ cannot both be nonempty by minimum weight eight. Every word $c$ would then be constant on the support of $b$, putting a two-position word into the dual code. This is impossible.

## 5. Why the exponents are 2, 11 and 22

Let $G$ be the preimage on weight two of the sign subgroup of §3, fixing the three tables setwise. Its kernel on the tables is $K$. Write $Z_0$ for the Klein four subgroup from [the tetrahedral action](FrameSymmetries.md#5-a-tetrahedron-in-the-symmetry-group). It is generated by $z_X,z_Y$, since the two signs are conjugate under table permutations and have different actions on the odd lines. In fact $z_X$ fixes the odd lines for $X$ and negates those for $Y,Z$ by §1. The action on all octad spaces is trivial for $Z_0$.

For $K$, the sign on the space of an octad $d$ is $(-1)^{r\cdot d}$, taking a representative $4r/\sqrt8\in D$ as in §3. The integer vector $r$ has even sum. Thus these signs define a functional on $\overline C$, and every such functional occurs by extending it linearly to the ambient binary space. Octads span $C$. Indeed there are 759 of them by §1, each five positions lie in at most one by minimum distance, and $759\binom85=\binom{24}5$. Subtracting an octad meeting any nonempty word in at least five positions decreases its weight. The map from $K$ to $\overline C^*$ therefore has rank 11, and its kernel of order four is exactly $Z_0$.

As $b,c$ vary over codewords, the same computation in §4 holds for the two corresponding types of sign lifts. The functionals $d\mapsto |b\cap c\cap d|\bmod 2$ span the dual by the zero-radical argument. Hence the commutators of $G$ fill $K$ modulo $Z_0$. Moreover $[G,K]\subseteq Z_0$ because each octad space is preserved by the diagonal energies and $K$ acts there by scalars.

For the reverse inclusion take a lift of $(0,b,b)$ with $b$ nonconstant. Its commutator with the element of $K$ represented by $4r/\sqrt8$ is $z_X^{b\cdot r}$ by the pairing in §2. Choose an even $r$ with odd pairing. Permuting the tables gives $z_Y$ as well. Finally $G$ commutes with $Z_0$ since it preserves each table and its common lines as a set. This proves the successive commutator identities

$$
[G,G]=K,\qquad [G,K]=Z_0,\qquad [G,Z_0]=1.
$$

The layers from the bottom up have dimensions $2,11,22$ over the binary field. This derives the three sizes using the opposite edges of a tetrahedron, linear functionals on the code modulo constants, and two independent choices of code signs.

[Exact checks](square_zero.py) · [Licenses and reuse](../../LICENSING.md)
