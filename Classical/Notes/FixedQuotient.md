# A specific subspace to look for at 59

[Overview](../FiniteSymmetry.md) · [Counting symmetries](PairCount.md) · [Proposed route from 59](Fifty-nine.md)

**Classical research note for review · 13 December 2026.** In the known example, reducing the primary multiplication table modulo 59 gives a 3,337-dimensional subspace with unusually strong properties. We describe it, then give tests for a proposed subspace in a different table. We have no construction of the subspace from the trace laws alone.

## 1. What happens in the known Monster

Let $M$ be the Monster. We use two special inputs about the known example. Its action on the primary space is absolutely irreducible in characteristic zero, and its order contains just one factor of 59. See the [ATLAS entry on the Monster](https://gaetan.chenevier.perso.math.cnrs.fr/ALG1/ATLAS.pdf#page=262) and [Höhn–Seysen](https://arxiv.org/pdf/2508.01037#page=1). The primary dimension is $d=47\cdot59\cdot71$. Take a stable integral model with perfect metric at 59 as provided by [Carnahan, Theorem 3.22](https://arxiv.org/pdf/1710.00737#page=32). The energy vector of norm squared 12 splits off at this prime.

Let $g$ have order 59. The following simple averaging argument is the reason the reduction is so constrained. Take a rank-one coordinate projection $T$ on the primary lattice. By irreducibility the sum of its conjugates is scalar. Taking traces gives

$$
\sum_{h\in M}hTh^{-1}=\frac{|M|}{d}I.
$$

The scalar is a unit at 59. Group the summands into cosets $\langle g\rangle h$ and divide by that scalar. After reduction, the identity has the form $\sum_{i=0}^{58}g^i Sg^{-i}$ for a matrix $S$. On a fixed vector $v$ this yields

$$
v=\sum_{i=0}^{58}g^i Sv=(g-I)^{58}Sv .
$$

Consequently, with $N=g-I$, we have $\ker N=\operatorname{im}N^{58}$. Since $N^{59}=0$, every Jordan block has length 59. This is the elementary projectivity argument for this representation. It uses the group as input.

The fixed subspace $W=\ker N$ therefore has the following properties.

* Its dimension is $196883/59=3337$.
* It is closed under the primary product, since $g$ preserves multiplication.
* It is totally isotropic. Indeed $W^\perp=\operatorname{im}N$ by orthogonality, and $W=\operatorname{im}N^{58}\subset W^\perp$.
* For every $w\in W$, the characteristic polynomial of $F_w$ is the 59th power of the characteristic polynomial of $F_w$ on $W$. The operator commutes with $N$. Successive quotients of the filtration by images of $N$ are each identified with $W$ by the appropriate power of $N$.

The characteristic polynomial test also holds for every sum of products of the $F_w$, since each commutes with $N$. The same argument works for 47 and 71, with dimensions 4,189 and 2,773. In every case the cubic vanishes on triples from $W$ because $W*W\subseteq W$ and $W\perp W$.

**How restrictive is that vanishing?** Over an algebraic closure in characteristic 59, even ignoring the metric and closure under products, the Grassmannian of 3,337-planes has dimension $3337(196883-3337)=645863002$. Vanishing on one specified plane imposes $\binom{3339}{3}=6198801189$ independent linear conditions on an unrestricted symmetric cubic, since restriction is surjective. Thus the incidence of such pairs has dimension strictly below that of the space of cubics. A general cubic has no such plane. The trace equations already describe a very special family, so this dimension count decides nothing about existence in that family.

## 2. Testing a proposed subspace

Work now with any primary table over a finite field $k$ of odd characteristic $p$ and a proposed fixed space $W$. We can ask for an order-$p$ symmetry fixing $W$ pointwise without assuming that its Jordan blocks have full length.

Compute the simultaneous commutant

$$
C=\{T:TF_w=F_wT\ \text{for every }w\in W\}
$$

by linear equations using a basis of $W$. Any symmetry fixing $W$ belongs to $C$. For the full-length pattern above we must have $\dim C\ge p$, since the first $p$ powers of $N$ starting with $I$ are independent in $C$.

**When $C$ is commutative**, the remaining search over $k$ can be performed by linear algebra. Put

$$
R=\{D\in C:D^p=0,\quad DW=0\}.
$$

The map $D\mapsto D^p$ is additive and Frobenius-semilinear on $C$, so this is a vector space obtained by linear equations over the prime field. It is a nilpotent algebra. Indeed its generators commute and every monomial repeating any basis element $p$ times vanishes. Consequently $1+R$ is an elementary abelian $p$-group, and every order-$p$ symmetry fixing $W$ lies in it.

Here is a way to impose the remaining equations without confusing addition of matrices with multiplication of group elements.

1. Use the filtration by powers $R^i$. Modulo $1+R^{i+1}$, multiplication in $1+R^i$ is addition in $R^i/R^{i+1}$. For each layer lift a prime-field basis by $D\mapsto I+D$. Together these lifts form a basis of the group in **multiplicative** coordinates.
2. Act by change of basis on the pair $z=(b,f)$ consisting of the metric and cubic. Use the span of its translates, obtained by closing its span under the generators. This space has a flag $0=L_0\subset\cdots\subset L_s$ with trivial action on successive quotients. The commuting differences of the generators from the identity are nilpotent, so they have a common kernel on any nonzero quotient. Iterating gives the flag.
3. Start with the whole group and descend the flag. If the current subgroup satisfies $hz-z\in L_i$, the map $h\mapsto hz-z$ modulo $L_{i-1}$ is additive in the multiplicative coordinates, because the group acts trivially on $L_i/L_{i-1}$. Take its kernel by linear algebra over $\mathbb F_p$, replacing the group basis by products with the computed exponents. At the bottom the resulting subgroup fixes both forms exactly.

A positive dimension at the end gives a nonidentity symmetry of order $p$. If the commutant is noncommutative the procedure still searches any selected commutative subalgebra containing the identity, with no general guarantee of completeness. The test concerns rational points over the chosen field. The tensor spaces may be very large. We have not run this on the full Monster.

A nontrivial symmetry found this way could be [lifted at a good prime](LiftTable.md). The missing step is finding a suitable $W$ and proving that a nontrivial element survives the tests. Even a closed isotropic subspace alone would give neither conclusion.

### A rejection test before checking any cubic entries

Suppose $C$ is commutative and we seek the full-length pattern, with $W$ the entire fixed space. Compute $J=\{S\in C:SW=0\}$. If the required symmetry exists, then $N=g-I\in J$ and every $S\in J$ commutes with $N$. Thus $S$ sends $\ker N^i$ into $\ker N^{i-1}$, since $SN^{i-1}$ kills the vectors in $\ker N^i$. So $J^p=0$. Moreover

$$
J^i P=\ker N^{p-i},\qquad
 \dim J^i P=(p-i)\dim W,\qquad 0\le i\le p .
$$

Indeed the inclusion from left to right follows by lowering the filtration. Conversely $N^iP=\ker N^{p-i}$ since all blocks have length $p$. One can reject a proposed $W$ if these dimensions fail, without knowing $N$.

There is also **at most one exact symmetry per class in $J/J^2$** when $J^p=0$ and the infinitesimal orthogonal stabilizer of the cubic vanishes, as in the [good-prime calculation](LiftTable.md#why-the-correction-works). To see this, take the ratio $h$ of two with the same class. Then $D=h-I\in J^2$, so $D^{(p+1)/2}=0$. The polynomial

$$
B(t)=\sum_{j=0}^{(p-1)/2}\binom tj D^j
$$

agrees with $h^t$ at the $p$ elements of the prime field. Preservation of the metric and the bilinear product by $B(t)$ are polynomial equations of degree at most $p-1$. They hold identically by interpolation. Hence $B'(0)$ is an infinitesimal symmetry. But $B'(0)$ is $D$ times a polynomial in $D$ with constant term one, so vanishing forces $D=0$. This proves uniqueness, with existence still open.

## 3. What can change in an unknown table

A good reduction alone supplies neither the Monster's irreducibility nor its group order. In particular one cannot assume all blocks have length $p$. There is a weaker test in the unramified case.

Suppose an order-$p$ symmetry of the reduction lifts with the same order over an unramified discrete valuation ring of mixed characteristic with uniformizer $p$. This applies under the [lifting hypotheses](LiftTable.md#statement) at unramified good primes $p\ge17$. **Only Jordan lengths $1,p-1,p$ can occur.** This is the familiar integral cyclic-group pattern, discussed over the $p$-adic integers in [Borcherds, Modular Moonshine III, §2](https://math.berkeley.edu/~reb/papers/modular3/modular3.pdf#page=4). Here is a direct proof using only the second digit.

Lift a Jordan basis, and write the lifted matrix as $I+N+pX$ with $N$ the integral block shifts, ones on the superdiagonal. Expand the $p$th power modulo $p^2$, subtract $I$ and divide by $p$. Reducing modulo $p$ gives

$$
0=\sum_{j=1}^{p-1}\frac{\binom pj}{p}N^j
    +\sum_{i=0}^{p-1} N^i X N^{p-1-i}.
$$

Indeed the first-order perturbation terms before simplification are $(I+N)^iX(I+N)^{p-1-i}$. The summed coefficient of $N^a X N^b$ is $\binom p{a+b+1}$, by counting subsets according to the position of their $(a+1)$st element. Only $a+b=p-1$ survives. On a diagonal block of length $2\le r\le p-2$, every entry of the second sum has column minus row at least $p-r\ge2$. It cannot cancel the ones on the first superdiagonal of the first sum.

**Why the shorter blocks matter.** Write $W=\ker N$ in the residue space and $J=W\cap\operatorname{im} N$. The restriction of the metric to $W$ has radical $J$, which is an ideal by [the fixed-pair argument](PairCount.md#2-an-exact-cancellation-test-in-the-residue-characteristic). The quotient $W/J$ has a nondegenerate metric and an induced product. For any operator $T$ commuting with $N$, write $T_r$ for its action on

$$
U_r=\ker N^r\big/\big(\ker N^{r-1}+N\ker N^{r+1}\big).
$$

Each length-$r$ block contributes one dimension to $U_r$ and none to the others. In a Jordan basis each diagonal block of $T$ has constant diagonal. Counting it $r$ times gives

$$
\operatorname{tr} T=\sum_r r\operatorname{tr} T_r
 =\operatorname{tr} T_1-\operatorname{tr} T_{p-1}
$$

in characteristic $p$ for the three allowed lengths. Here $U_1=W/J$. Take $T$ to be a product of slices at fixed inputs. Its action on $U_1$ is the product of the corresponding quotient slices. All the tree expressions on the right of the trace laws pass to the quotient by closure and the radical property. In the absence of length-$(p-1)$ blocks the quotient obeys those same mixed identities. In their presence one must account for the subtracted trace. In the known full-length example the quotient is zero. Thus an argument requiring a nonzero smaller algebra would miss precisely that example.

## 4. A control in the same dimension

The subspace conditions in §1 do not by themselves imply symmetry, even over an algebraic closure. Here is a separate example. It does **not** satisfy the prescribed mixed trace equations.

In $k=\mathbb F_{59^3}$ take 3,337 different nonzero additive cosets of $\mathbb F_{59}$. There are $59^2-1=3480$ available. Use one coordinate for every element of each chosen coset. On these 196,883 coordinates take coordinatewise multiplication and the diagonal metric whose weight at coordinate $a$ is $a$ itself. All weights are nonzero and distinct. The metric is invariant, so it defines a symmetric cubic.

Let $W$ consist of the vectors constant on each coset. This space has dimension 3,337 and is closed under multiplication. Each coset has sum zero, so the metric vanishes on $W$. For any $w\in W$, multiplication is scalar on each block of 59 coordinates. Its characteristic polynomial is the 59th power of the one on $W$. The commutant contains arbitrary endomorphisms within each block.

But every algebra automorphism permutes the primitive coordinate idempotents, and their different squared lengths forbid any nonidentity isometry. This remains true over the algebraic closure. With **all** weights instead equal to one, simultaneous cyclic shifts inside the blocks preserve both the product and the metric. The same subspace and characteristic polynomial test cannot separate these two cases.

What is missing is control of the products involving vectors **outside** the proposed fixed space, together with the metric on those vectors. The first trace already excludes this coordinate example. The [separate construction at 19](Asymmetric19.md) tests the first three traces in full dimension.

## 5. Two linear systems for the known example

Here is a way to check the size of the commutant in §2 **when the full-length symmetry is already available**. It applies to any simultaneous family of matrices commuting with $N$, all of whose Jordan blocks have length $p$. It uses only the first two layers of these matrices in a Jordan basis.

Write $m=\dim W$, and choose the chain order so that $N$ acts as multiplication by $t$ on

$$
P=(k[t]/(t^p))^m .
$$

Then for $w\in W$, multiplication by $w$ is linear over this ring. In chain coordinates write

$$
F_w=M_w+tB_w+t^2 A_{w,2}+\cdots+t^{p-1} A_{w,p-1}.
$$

All coefficient matrices have size $m$. In particular $M_w$ is the matrix of multiplication on $W=t^{p-1}P$.

**Claim.** The simultaneous commutant in **all** $k$-linear endomorphisms is exactly $k[N]$ if and only if both tests pass.

1. The only common solutions to $M_wX-XM_w=0$ are scalars.
2. There is no common solution to $M_wX-XM_w=B_w$.

It suffices to test a basis of $W$. Both systems have the same coefficient matrix. The second asks whether the first-order terms can be removed simultaneously by a change of basis.

**Proof.** Write a commuting operator $T$ in blocks $T_{ij}$, with $0\le i,j<p$ indexing output and input powers of $t$. We must allow operators that do not a priori commute with $N$. For nonzero $T$, choose the least $h=i-j$ with a nonzero block. The equation on that diagonal says that each $T_{ij}$ there commutes with every $M_w$. By the first test write it as $a_{ij}I$. Take out-of-range entries to be zero.

On the next diagonal, $i-j=h+1$, higher coefficients of $F_w$ multiply zero blocks. The equation becomes

$$
M_w T_{ij}-T_{ij}M_w
 =(a_{i,j+1}-a_{i-1,j})B_w .
$$

By the second test the difference on the right must vanish. Successive entries on the original diagonal agree. If $h<0$ the first entry also equals zero by taking $i=0$ and $j=-h-1$, a contradiction. Thus $h\ge0$. The diagonal is constant, including the case of a single bottom-left block. Subtract its scalar times $N^h$ and repeat. This proves $T\in k[N]$.

Conversely, if the first test fails, put a nonscalar commuting solution in block $(p-1,0)$ and zeros elsewhere. If the second fails with solution $X$, put $I$ in block $(p-2,0)$ and $-X$ in $(p-1,0)$, with all other blocks zero. Either construction commutes with every $F_w$ and lies outside $k[N]$.

For $p=59$ this replaces a search over $196883$-square matrices by two systems on $3337$-square matrices. One can start with a few $w$ and add more only if the common kernel is still too large or the inhomogeneous system is still consistent. Passing both tests for a subset suffices. Failure on a subset is inconclusive. The [small checks](check_two_vectors.py) compare both predictions with direct matrix computations. The actual Monster calculation is open.
