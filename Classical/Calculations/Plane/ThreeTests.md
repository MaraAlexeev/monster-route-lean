# Three tests from one triple of affine points

*Classical proof proposal · 16 December 2026 · AI-generated for independent review*

[Setup and cube count](RowSigns.md) · [Finite checks](three_tests.py) · [Illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#three-tests)

Mark $0,1,3,9$ on the circle of thirteen points. On the remaining nine points, start with $4,7,11$. Multiply the labels by three twice, always reducing modulo thirteen. This gives

$$
\{4,7,11\},\qquad \{7,8,12\},\qquad \{8,10,11\}.
$$

For each triple take the **product** of its three coordinate sign changes. We propose that these three products suffice in place of the previous eight individual tests. There are two things to explain. Why should these combinations suffice? And why should any of them preserve the two subspaces in question? This note addresses the first question. With one comparison of two stars, or equivalently the ordered product relation, the new argument answers the second on both [the tensor space](TensorStars.md) and [the even space](EvenStars.md).

## 1. Statement

Use the ternary orthogonal space, right actions, rotation $U$, point pairs $p_i$ and given stars $s_i$ in [the construction](FromFlag.md). Let $D=\{0,1,3,9\}$ and $F$ be the nine affine points outside $D$. Write $E$ for the symmetric and short summands together, $T$ for the spin tensor summand, and $z$ for the sign negating $T$ alone. Use the [form of LineRigidity §1](LineRigidity.md#1-what-is-given-and-what-follows), with trace product on symmetric matrices and orthonormal short and $M,N$ coordinates. Let $x$ be an unknown isometry with the following properties.

* $(p_i x)^3=1$ on $D$, including $p_0=1$, and $(p_f x)^2=1$ on $F$.
* $x$ commutes with $s_1,s_3,s_9$.
* For $1\le j\le12$, with $p=p_{-j}$ and $y=x^{U^j}$, the line comparison $x^{-1}p y=y^{-1}p x$ holds.

For $v\subseteq F$ let $Y(v)$ be the product, in increasing order, of the [given row sign changes](SignLift.md) indexed by $v$. Require that **each of the three displayed products** preserve the two subspaces

$$
E\cap Ex,\qquad T\cap Tx.
$$

**Conclusion.** With $w=\widehat T_\Omega$ the prescribed all-ones bit translation, we have $z^x=w$ and $z^{x^{-1}}=zw$. The [common basis argument](CycleFreedom.md) can then be applied. The full reconstruction also keeps the 24 fixed diagonal units.

A second version uses five individual points. Leave out four affine points whose twelve ordered differences give every nonzero residue modulo thirteen once. For example take $2D+2=\{2,4,7,8\}$ and test the five remaining affine points $5,6,10,11,12$. The same conclusion holds for every one of the nine such choices.

## 2. What the three tests do

On the twelve binary coefficient positions a set $v$ denotes its indicator. The corresponding codeword on 24 positions is the sum of its flag rows. The two descriptions matter here. On the singleton spaces, $Y(v)$ translates an index $d$ by $v$. On the 24 coordinates it gives the diagonal sign $E_v$ of the codeword.

![The 24 positions split into eight triples according to their three signs.](../../Papers/figures/three-tests.svg)

The three chosen words and their four other nonempty sums all have weight twelve. Each of the eight possible sign patterns occurs exactly three times. For example, the pattern $+++$ belongs to $P_2,P_5,P_6$, and $---$ to $P_1,P_3,P_9$.

Put $t=z^x$. By [the cube argument](RowSigns.md#2-count-three-signs-at-once), $t$ commutes with $z$, negates 1,242 specified singleton spaces, and has negative dimension exactly 49,152 on $E$. Since $Y(v)$ is an isometry preserving $E,T$, the two invariance tests together say exactly that $Y(v)$ commutes with $t$.

The eight shifts from the three triples take those 1,242 spaces onto all 2,048. Hence $t$ negates the full singleton space $W$ and fixes its complement $C$ inside $E$. Thus $t=w$ on $E$. As in [the earlier argument](RowSigns.md#3-a-geometric-condition-that-suffices), the exchange of multiplicities along cube edges now gives $z^{x^{-1}}=zt$ on the whole space.

For the tensor, the block $T_d$ consists of the two spin indices $d,d+\Omega$, each with 24 positions. Use their sum and difference spaces $M_d,N_d$. Each selected operation acts by $E_v$ up to a scalar on $M_d$ and takes $N_d$ onto $N_{d+v}$ by $E_v$ up to a scalar. These facts follow by composing the individual row formulas. No selected offset is zero modulo $\Omega$.

Since $t$ preserves $T_d$, commutation forces it to preserve $M_d$, the part staying in that block under $Y(v)$, and hence $N_d$. An affine point pair exchanges the two spaces and conjugates $t$ to $zt$. The two restrictions are therefore opposite. The restriction on $M_d$ commutes with each $E_v$ and is unchanged by the selected shifts, by applying the same commutation on $N_d$. It is also unchanged by the three infinity bits, since the infinity point pairs now commute with $t$.

Let $B$ be the binary span of the selected offsets and the all-ones affine vector $\Omega$. What remains is one orthogonal involution $A_s$ of size 24 for each class

$$
s\in V=\mathbb F_2^F/B.
$$

We allow the identity. There are 32 classes for the three products and eight classes for the five individual tests. On the original spin coordinates $t$ exchanges $d,d+\Omega$ and applies $A_s$ to their 24 positions. Here $s$ is the affine part of $d$ modulo $B$. Every $A_s$ commutes with the selected coordinate signs.

**Control.** Even independent diagonal choices for the 32 matrices give $2^{768}$ possibilities before imposing the line comparisons. Conjugate the reference $X$ by the identity on $E$ and on spin indices below 2,048, applying $A_s$ at the complementary index. This commutes with the point pairs and the three given infinity stars. It gives exactly the stated $t$ and passes the three combined tests. For instance choosing $-I$ on just one class and $+I$ elsewhere fails every individual affine row test. No single affine bit belongs to $B$, by the weights eight and twelve and their complements.

## 3. Why the line comparison still works

In [the eight-point proof](RowSigns.md#5-a-vector-cannot-occupy-two-different-blocks), the rotated sign $r=t^{U^j}$ moved a whole block to another block. With $A_s$ varying, it suffices to use **a whole cube** instead. Its index is just the affine part of $d$ modulo $\Omega$.

To see this, diagonalize the twelve point pairs on the spin space. There is one spin line for each assignment of thirteen bits $\xi_i$ up to simultaneous complementation, with $p_i$ acting by $(-1)^{\xi_i+\xi_0}$. Indeed affine point pairs are already diagonal, and the three infinity point pairs flip independent bits. Taking sums and differences in those bits gives the asserted basis. Each spin line still carries 24 positions. Its cube index is the restriction of $\xi$ to $F$ modulo complement.

The translation $T_\Omega$ flips all affine bits, equivalently the four bits of $D$. The rotation sends a character $\xi$ to $\tau\xi$ with $(\tau\xi)_i=\xi_{i+1}$. Thus $r$ flips the four bits of $D-j$, whatever matrices it uses on the 24 positions. Exactly three of these bits are affine for every $j\ne0$, so $r$ moves each tensor cube to a different cube.

Here are the details of the line comparison. Let $H,J$ be the positive and negative parts of $t$ on $T$. Then $x$ cycles $W,H,J$ preserving block indices, and preserves $C$. Use primes for their rotations by $U^j$. Write $t^p=z^b t$ and $r^p=z^k r$ as in the earlier proof. Conjugating $z$ by the two equal line words gives

$$
r^{1+b}t^y=t^{1+k}r^x .
$$

Apply this to $W_d$. On the right the tensor component comes from $J_d$ passing through $r$ and then $x$, so it occupies just one cube. On the left the initial power of $r$ keeps the input in $C'\oplus W'$. Since $t=w$ on $E$, it preserves $C'$ by the signed permutation action of the rotation. Thus $C'$ contributes no tensor part under $y^{-1}ty$, and $W'$ contributes only to $J'$. A vector in $J'$ is negated by $r$, so it cannot be supported on a single cube unless it vanishes. Consequently $r$ sends $J_d$ into $J$ for every $d$. Orthogonality gives $[t,r]=1$ on $T$.

## 4. Two independent readings of the same point labels

Write $\pi\xi$ for the affine restriction modulo $B$. The two readings $s=\pi\xi$ and $h=\pi\tau^{-j}\xi$ can be specified independently for every nonzero $j$. For the triples, each of the $32^2$ ordered pairs occurs on exactly four of the 4,096 spin lines.

There are two ways to check this. Count all pairs directly. Or take the even binary masks on $F$ perpendicular to the selected offsets. None of the nonzero masks remains in this space under a nonzero turn. Hence the two sets of linear functionals have independent spans. In the five-point version the masks are even subsets of the four omitted points. Those points and any nontrivial turn intersect in just one place, too little for a nonempty even subset.

Let $R$ denote the coordinate rotation, $A_h^{(j)}=R^{-j}A_h R^j$ and $a_j=\pi 1_{D-j}$. Commuting $t$ past $r$ gives, for all $s,h$,

$$
 A_s A_{h+a_{-j}}^{(j)}= A_h^{(j)} A_{s+a_j}.
 \tag{1}
$$

The scalar spin factors cancel because $T_\Omega$ and its rotated copies commute, as checked from the bit table. Compare (1) for $s$ and $s'$ using $A_s^2=I$. We get

$$
 (A_s A_{s'}) A_h^{(j)}=A_h^{(j)} (A_{s+a_j} A_{s'+a_j}).
$$

Applying this twice shows that **every product $A_s A_{s'}$ commutes with every rotated product $A_h^{(j)} A_{h'}^{(j)}$**. In particular each product commutes with all its own rotations.

## 5. A test in 24 dimensions

We use the following finite lemma twice.

**Lemma.** For either choice of tests, an orthogonal matrix $G$ commuting with the selected $E_v$ and all its own rotations $R^{-j}GR^j$ is $I$ or $-I$.

First put $K=G-G^{\mathsf T}$. Since $G^{\mathsf T}=G^{-1}$, this skew matrix commutes with every rotated copy of itself. Its only possible entries join positions with identical sign patterns. For the three products this gives $8\binom32=24$ variables. Expand the upper triangles of

$$
 K(R^{-j}KR^j)-(R^{-j}KR^j)K=0,\qquad 1\le j\le6.
$$

Regard the quadratic monomials as independent unknowns. The [exact calculation over the ternary field](three_tests.py) gives the following ranks.

| Choice | Skew variables | Quadratic monomials | Rank | Symmetric variables | Rank of commutation with $R$ |
|---|---:|---:|---:|---:|---:|
| Three products | 24 | 300 | 300 | 48 | 47 |
| Five individual operations, each of nine choices | 16 | 136 | 136 | 40 | 39 |

In particular all squares vanish, so $K=0$ and $G$ is an involution or the identity. Its thirteen rotations commute pairwise. Their simultaneous eigenspaces are permuted by $R$. An orbit of thirteen such spaces would give a nonzero fixed vector by summing the thirteen images of a nonzero vector in one space. But $I+R+\cdots+R^{12}=0$ and $13\ne0$ in the field. Thus every simultaneous eigenspace is invariant under $R$, and $G$ commutes with $R$. The last two columns now give a one-dimensional solution space containing $I$. This proves the lemma.

Applying the lemma to $G=A_s A_{s'}$ gives $A_s=\epsilon_s A$ for signs $\epsilon_s$ and a single matrix $A$.

## 6. Why even a minus sign is too much

Equation (1) says that $A$ commutes or anticommutes with each rotation. Write $A_i=R^{-i}AR^i$. Record the signs in a binary matrix $M$ by

$$
 A_i A_j=(-1)^{M_{ij}}A_j A_i .
$$

This matrix is circulant. Every row has even sum because the diagonal vanishes and the two opposite offsets have the same entry. If $M$ is nonzero its binary rank is twelve. Indeed its rows span a nonzero cyclic subspace of the even words of length thirteen. The cyclotomic polynomial $1+X+\cdots+X^{12}$ is irreducible over the binary field, since doubling modulo thirteen has order twelve. Thus any nonzero even word and its shifts span the whole even space.

A rank of twelve is impossible. Conjugating a product of the $A_i$ by the thirteen $A_j$ gives the signs obtained by adding the corresponding rows of $M$. Every product is invertible. Different sign patterns give independent simultaneous eigenvectors in the space of matrices. We would therefore need $2^{12}=4\,096$ independent matrices in dimension $24^2=576$.

So $A$ commutes with all its rotations. The lemma gives $A=\pm I$. In (1), the ratios $\epsilon_{s+a_j}/\epsilon_s$ and $\epsilon_{h+a_{-j}}/\epsilon_h$ are equal for arbitrary $s,h$. Hence the signs are unchanged by $a_j+a_{-j}$. These six offsets span $V$ in each case, by the binary check. All signs agree. Now $t=w$ or $zw$, and the [two traces](FrameTest.md#3-two-traces-exclude-the-opposite-orientation) exclude $zw$.

## 7. How the triple was chosen

The multiplier $i\mapsto3i$ preserves the marked line. Start with an affine triple and its two images. Up to cycling these three choices, the following filters give the indicated counts.

| Condition imposed successively | Remaining orbits |
|---|---:|
| The three shifts are independent modulo $\Omega$ | 18 |
| All seven nonempty sums have weight twelve | 12 |
| The two readings in §4 are independent at every turn | 5 |
| The six final offsets in §6 span the quotient | 1 |

The last orbit is the one beginning with $4,7,11$. This uniqueness concerns the stated filters. Other proofs could use other triples.

**A limit of the counting method.** Starting with just the 1,242 spaces from the cube argument, the best two affine offsets and all their sums reach 2,024 of the 2,048 spaces. The check tests all 32,385 unordered pairs of distinct nonzero affine offsets modulo complement. Three combined offsets attain full coverage. For comparison, three *individual* affine points reach at most 2,040 spaces, and all 126 choices of four individual points reach every space. Coverage alone says nothing about the remaining tensor matrices. With only four individual tests there are five points left over, hence twenty ordered differences and only twelve nonzero residues. The independence argument for four omitted points no longer applies.

## 8. A second check of the lemma for the three products

There is a smaller way to verify the delicate part of §5. Each of the eight sign classes has size three. An orthogonal matrix on a ternary three-space is a signed permutation, since a vector of norm one has exactly one nonzero coordinate. Consequently $L=G^8$ on each triple is either the identity or a signed three-cycle of order three.

If $L\ne I$, its thirteen rotations are commuting matrices of order three. They have a common nonzero fixed vector in characteristic three. Indeed the differences from the identity are commuting nilpotent operators, so one can successively take kernels. Thus the images of the differences together span a proper subspace, orthogonal to that vector.

On an active triple $(i,j,k)$, the image of $L-I$ is perpendicular to a fixed vector with coordinates $(1,a,b)$, where $a,b=\pm1$. Its basis can be taken as $e_j-a e_i,e_k-b e_i$. There are 32 candidate planes. The span of all thirteen rotations is proper for only eleven of them. Of pairs on distinct triples, only four have proper combined span. All four use the same two triples, $+++$ and $---$, so no third active triple is possible.

For each of the eleven single planes and four possible sums $W$, the check finds a turn for which $W$ and $WR^j$ have zero intersection but are not orthogonal. This is impossible. For commuting $L$ and $L^{(j)}$, the image of $(L-I)(L^{(j)}-I)$ belongs to both images. Zero intersection makes the product zero, forcing $W$ into the fixed space of $L^{(j)}$, which is perpendicular to $WR^j$.

It follows that $G^8=I$. The rotations of $G$ are simultaneously diagonalizable over a splitting field, so the same orbit argument gives $GR=RG$. In the triple $P_2,P_5,P_6$ the corresponding rows of $R$ have 16, 7 and 7 nonzero entries. Thus $G$ must fix the line of $P_2$. Its images under powers $1,2,3,4,6$ of $R$, projected onto any one triple, span that triple. All have the same eigenvalue under $G$ since the projections commute with $G$. Hence $G$ is scalar.

## Reproducing the checks and the open question

Run the following in this directory with Python and NumPy.

~~~sh
python3 -B three_tests.py
python3 -B frame_test.py
~~~

The [script](three_tests.py) includes both checks of the lemma and counts character pairs directly as well as testing independence by binary masks. They share the flag coordinates and rotation. The [diagram generator](three_picture.py) reads the signs from the code.

**What remains open?** The [one-pair proof](CalculatedSign.md) assumes a comparison implied by the ordered product of the thirteen calculated stars. Can the local and line equations alone force the three products of row operations to preserve the common spaces? The three original commutations with the given stars at infinity are retained in both questions.
