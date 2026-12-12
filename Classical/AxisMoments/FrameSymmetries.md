# Why the three coordinate systems really can be exchanged

[Overview](FirstCoordinateSearch.md) · [The three tables](SharedFrames.md) · [The code](LeechFromProducts.md) · [The classical rotation](../Notes/ThreePieces.md)

**Classical argument for human review · 12 December 2026.** AI-generated. We assume [the ambient VOA hypotheses](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication) and a full coordinate table. We use the earlier proposed derivations of the shared frames and their common lines. We make no prior identification with Moonshine, its group or a lattice construction.

The three tables share 24 diagonal entries. Each pair of positions has three off-diagonal entries, one per table. **How can we exchange two entire tables at once?**

Use the third table. The sum and the difference of two corresponding entries are eigenvectors. One involution gives those two eigenvectors opposite signs at *every* pair of positions. In the original basis this exchanges the entries. The involution comes from a part of the theory with central charge one half. Its fusion rules guarantee that the sign change respects every product, including those outside the three tables.

## What follows

Consider the real VOA automorphisms fixing the 24 diagonal stresses individually.

* They contain a copy of $S_3$ permuting the three tables. In suitable coordinates the permutations have no signs on the 852 dimensions they span.
* Their entire **image on those 852 dimensions** is

$$
\{(b_X,b_Y,b_Z)\in\overline C^3:b_X+b_Y+b_Z=0\}\rtimes S_3,\qquad
\overline C=C/\langle\mathbf1\rangle ,
$$

where $C$ is the same binary Golay code in all three tables. The sign subgroup of this image has order $2^{22}$.

* On all states there is even a copy of $S_4$, the symmetry group of a regular tetrahedron. The three coordinate systems correspond in this action to the three pairs of opposite edges. Exchanging two systems can be done in two different ways that have identical effects on the 852 dimensions.

The [companion proof](FrameSpaces.md) computes the kernel on weight two and shows that the signs cannot all be lifted as a commuting group. Frame symmetries of the Monster are classical. The point of this argument is how little information about products outside the 852 dimensions is needed to produce them.

## 1. A sign change with a calculable effect

Name the tables $X,Y,Z$. In $X$, write $e_u$ for the projection onto a real unit vector $u$. On any of the 98,280 [common lines](SharedFrames.md#1-directions-detected-from-outside-the-table) choose a real unit vector $m_u$. The label $u$ is determined up to sign by

$$
A m_u=2(u^{\mathsf T} A u)m_u\qquad(A\in X).
$$

We have $m_u^2=4e_u$. The two perpendicular Ising vectors

$$
a_\pm=\tfrac12(e_u\pm m_u/\sqrt2)
$$

give commuting Ising energies with sum $L_{e_u}$, where $L$ denotes multiplication. Take $p=\tau_{a_+}$. By the Ising fusion rules this is an automorphism of the entire VOA. It changes sign on the Ising modules with lowest weight $1/16$ and fixes those with lowest weights $0,1/2$. See [Sakuma, §2](https://arxiv.org/pdf/math/0608709#page=2) for Miyamoto's rule and its hypotheses. This real involution preserves the metric.

**It fixes $X$ pointwise.** Use a basis beginning with $u$. Both Ising vectors are fixed. A matrix supported on the perpendicular block is killed by $a_+$. An off-diagonal matrix joining $u$ to that block has $a_+$-energy $1/2$, since $L_{e_u}$ acts by one and $m_u$ multiplies it to zero.

**On the other common lines the rule is parity.** For $v\ne\pm u$, the possible absolute inner products are $0,1/4,1/2$ by [the angle table](LeechFromProducts.md#1-a-short-route-through-sphere-packing). The $e_u$-energy is $2(u,v)^2$. On the orthogonal complement of the two Ising vectors the individual energies in weight two are $0,1/16,1/2$. For total energy $1/8$ both energies must be $1/16$. For total energy zero or $1/2$ neither can be $1/16$. Thus the sign is determined even when the individual energies are not. Including $m_u$ itself, we get

$$
p m_v=(-1)^{4(u,v)}m_v . \tag{1}
$$

Changing the representative of either direction leaves the sign unchanged. The two choices of Ising vector give the same restriction here.

## 2. Why a single involution exchanges all 276 pairs

Use the [choice of coordinate signs](SharedFrames.md#5-a-symmetry-of-the-852-dimensional-algebra) for which $X_{ij}Y_{ij}=-2Z_{ij}$ and cyclically. Denote the ordinary unit coordinate vectors by $f_i$. Then

$$
\frac{Y_{ij}+Z_{ij}}{\sqrt2},\quad \frac{Y_{ij}-Z_{ij}}{\sqrt2}
 \quad\text{have respective labels in }X\quad
 \frac{f_i-f_j}{\sqrt2},\quad \frac{f_i+f_j}{\sqrt2}.
$$

Indeed the $X_{ij}$ eigenvalues are $-2,+2$, the two occupied diagonal energies are one and all other entries of $X$ act by zero.

Pick a common direction $u$ with $2u=a/\sqrt8$ where **all entries of $a$ are odd**. Such labels exist with any chosen exceptional position by the [energy count](LeechFromProducts.md#2-the-binary-code-in-a-shared-frame). The two exponents in (1) are

$$
(a_i-a_j)/2,\qquad (a_i+a_j)/2.
$$

They differ by the odd integer $a_j$. Reversing the change of basis gives

$$
pY_{ij}=(-1)^{(a_i-a_j)/2}Z_{ij},\qquad
 pZ_{ij}=(-1)^{(a_i-a_j)/2}Y_{ij}.
$$

This calculation works on every pair simultaneously. The sign is positive if the two residues agree modulo four.

## 3. An actual group of six symmetries

Choose one odd label in $X$ and one in $Y$. Orient their coordinates independently so that both numerators have all entries congruent to one modulo four. A basis sign change in $X$ at position $i$ multiplies each incident edge by that sign. Apply to $Z$ at each position the product of the two chosen basis signs. This keeps all the mixed products in the convention of §2.

Now the two Miyamoto involutions $p,q$ act on the three tables by the unsigned permutations $(Y\,Z)$ and $(X\,Z)$. Their product acts there with order three. On the entire VOA, [Sakuma's six-transposition theorem, Theorem 4.3](https://arxiv.org/pdf/math/0608709#page=14) gives order at most six. We are using the compact real form, positive invariant form, CFT grading and vanishing weight one. Hence

$$
R=(pq)^2,\qquad |R|=3,\qquad pRp=R^{-1}.
$$

The group generated by $p,R$ has at most six elements by these relations and already has six different restrictions. This proves the first assertion. We have made no choice of a lift on the remaining states. The Ising involutions supply that action directly.

## 4. Exactly which signs extend?

The unsigned permutations carry the common-line configurations onto one another with unchanged position labels. Therefore the three codes coincide. The binary code defined using even numerators is independent of axis orientations, since changing signs leaves the residues of those numerators modulo four unchanged. The all-ones word belongs to $C$ by self-duality and even weights.

Keep the exceptional position in $X$ fixed. Relative to the chosen numerator of §3, the residue patterns of all 4,096 signed odd numerators run over $C$. Indeed subtract the reference numerator and divide by two modulo two. The result is in $C$ by its definition on even numerators. All these words are distinct because the absolute value at each position is prescribed and its two signs differ modulo four. There are exactly $2^{12}$ words.

For a word $b$ the exchange in §2 now has sign $(-1)^{b_i+b_j}$ at $ij$. Compose it with the unsigned exchange. This realizes the signs $(0,b,b)$ on the three tables, where a word acts by its two endpoint signs on each edge. Permuting the tables and composing realizes every triple in the stated subgroup. Complementing a word has no effect.

Conversely any real VOA automorphism fixing the 24 stresses individually permutes the three tables by [the uniqueness of the three families](CoordinateQuartic.md#the-actual-families-of-solutions). Remove that permutation. In each table each edge is now preserved as a line by its diagonal energies. Its multiplier is a sign. Products on triangles force the sign at $ij$ to be the product of two vertex signs, by using any one vertex as reference. Preservation of the common lines forces the signs to come from $C$ by the [sign criterion](LeechFromProducts.md#3-a-sharp-restriction-on-signs). Finally the mixed product on each edge forces the product of its three signs to be positive. Equivalently the three words sum to zero modulo the constant word. This proves the upper bound as well.

## 5. A tetrahedron in the symmetry group

Take the exceptional position to be the same in the two odd labels in §3. Call their real common-line vectors $m,n$ and their directions $u,v$, respectively. Let $a_\pm$ be as in §1 and take $b_+=(e_v+n/\sqrt2)/2$ in the second description. Only the diagonal components of $e_u,e_v$ pair across the two tables. The mixed terms with just one of $m,n$ vanish by their fractional coordinate energies. Thus

$$
(a_\pm,b_+)=\frac{81+23}{8\cdot32^2}\ \pm\ \frac{(m,n)}8
 =\frac{13}{1024}\ \pm\ \frac{(m,n)}8.
$$

The pairs are distinct since their involutions have different effects on the tables. By [Sakuma, Lemma 4.1 and Theorem 4.4](https://arxiv.org/pdf/math/0608709#page=14), the possible inner products of distinct Ising vectors, multiplied by 1,024, are

$$
0,\quad 4,\quad 5,\quad 6,\quad 8,\quad 13,\quad 32 .
$$

Only $13+13$ gives 26. Thus $m\perp n$, and the two products $\tau_{a_\pm}\tau_{b_+}$ have order three. Indeed the union of the two Ising orbits has size three, so the product cubed is the identity by the lemma, and already acts as a three-cycle on the tables.

Write $p'=\tau_{a_-}$. The commuting Ising actions give $pp'=p'p$. These are distinct involutions. On the 98,304 dimensions perpendicular to $X$ and its common lines, the total energies are $1/16,9/16$. Exactly one of the two Ising energies must be $1/16$, so $pp'$ acts by minus one there.

Now $p,q,p'$ satisfy the defining relations of three consecutive transpositions in $S_4$. The resulting quotient acts as $S_3$ on the tables, with $p$ and $p'$ inducing the same transposition. The kernel of the usual action of $S_4$ on the three opposite-edge pairs is the Klein four group. Its three nonidentity elements are conjugate. Killing any one kills them all, whereas $pp'$ survives. Hence the quotient is faithful.

This is a conditional explanation of the tetrahedral symmetry in the full theory. The extra distinction between $p$ and $p'$ can only be seen outside the three tables. The calculation does not show that an arbitrary tetrahedron supplies Moonshine.

[Further consequences](FrameSpaces.md) · [Arithmetic tests](square_zero.py) · [Licenses and reuse](../../LICENSING.md)
