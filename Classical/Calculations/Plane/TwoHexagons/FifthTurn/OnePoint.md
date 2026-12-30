# One point on all 196,884 dimensions

[Three strings](ThreeStrings.md) · [Binary signs](../Witness/Affine.md) · [Verification](OnePoint.py) · [Output](OnePoint.txt)

**A construction for one origin.** Take twelve line switches on one real vector space. We construct the switch at the origin, with all four incident braids, all eight nonincident commutations, and the four prescribed star products. The switch commutes with the eightfold coordinate symmetry and with 24 prescribed block exchanges away from the origin. The same rule identifies every one of the 2,048 pairs of opposite spaces in [the proposed experiment](ThreeStrings.md#what-to-test-first).

The main observation fits on a drawing. Write the 24 answers to one question as dots. Every other list of answers is a translate of these same dots. Two different dots determine a unique pair sum, so there is only one way to align each list with the first. Once the dots match, the four ways of assigning a sign to each remaining position agree.

The [six-line construction](FromThreeStrings.md#change-the-origin-using-six-lines) supplies the translation to the next point. The outside block exchanges below are specified operators. The fast test only uses them as symmetries. It does not require their identification as products at other points.

## Twelve bits on each side

Use the drawing and binary block maps of [ThreeStrings.py](ThreeStrings.py). Let $m$ be the mask of the four lines at the origin. All dot products of masks are binary. In each short label write $A$ for the eight line bits off the origin and the four star bits through it. Put the complementary bits in $B$, keeping the same order of lines. Write $[B]$ for $B$ modulo adding $m$. The short labels still satisfy $A\cdot B=0$.

Use the proposed positive and negative spaces for $z$.

* On the positive space put one unit vector $d(A,B)$ per short label and the symmetric square of a real coordinate space with 24 orthonormal axes. These contribute $98,280+300$ dimensions.
* On the negative space take all $4,096$ words $A$, with a copy of the 24 axes at each word. Denote its basis by $e(A,c)$, where $c$ names an axis.

On the short labels let $D_i$ and $X_i$ read the signs $A_i$ and $B_i$, respectively. Both fix the symmetric square pointwise. On the negative space $D_i$ reads $A_i$, and $X_i$ adds the unit bit $e_i$ to $A$. A sign bit $h$ denotes the scalar $(-1)^h$. The line operator $p_i$ is $X_i$ through the origin and $D_i$ elsewhere. Its star $s_i$ is the other operator. In particular $[D_i,X_i]=z$. In any such negative space the $X_i$ carry each reading to every other one, so they all have equal dimension. Here that dimension is $98,304/4,096=24$.

## The 24 dots and the three-way exchange

Call $A$ odd when $A\cdot m=1$. Take the 24 values of $[B]$ occurring with one odd $A$. Translate one of them to zero, trying all 24 choices, and take the lexicographically first sorted list $C$. Use the smaller of the two binary representatives of each class. The replay verifies that the 276 unordered sums of distinct dots are distinct. A nonzero translation preserving $C$ would give twelve pairs with the same sum. Hence each of the 2,048 odd lists has **at most one** alignment. The check finds one in every case. Write $B_A(c)$ for the actual second mask paired with $c\in C$ by that alignment.

Define the point switch $M$ on the odd words by

$$
d(A,B_A(c))\ \longleftrightarrow\ (-1)^{A\cdot c}e(A,c).
$$

For even $D$ put a sign on $e(D,c)$ with bit

$$
W(D,c)=\big(B_{D+e_i}(c)\big)_i,\qquad i\in m .
$$

All four answers agree at all $49,152$ positions. To see the braid with $p_i$, take $A=D+e_i$. On the three vectors $d(A,B_A(c)),e(A,c),e(D,c)$ the point exchanges the first two with a sign, and the line exchanges the last two. On their respective fixed coordinates both act by the same sign $(-1)^{W(D,c)}$. Their product is a signed three-cycle with positive sign product. This proves the braid on $147,456$ dimensions.

## The remaining positive space

**At zero.** The 552 short labels with $A=0$ have $B=c+d$ or $c+d+m$ for an unordered pair of distinct dots. Use those two unit vectors in that order, followed by the normalized symmetric off-diagonal vector on $c,d$. On this triple reflect perpendicular to the unit vector

$$
(1,-1,\sqrt 2)/2.
$$

Equivalently, fix the normalized sum of the two short vectors and exchange their normalized difference with the negative of the third vector. Fix all 24 diagonal directions. Each line through the origin negates exactly one of the first two vectors, so its reflecting normal has absolute inner product $1/2$ with the new one. The product has cube one.

**On each nonzero even reading that occurs.** Choose the smaller side of the partition of $C$ by the bit $A\cdot c$. This side $O$ has eight positions. Its sum is zero. The sums of even subsets of $O$ label 64 elements, each represented by two complementary subsets. Fix the smallest $B_0$ in the reading. The map $B\mapsto x=[B+B_0]$ identifies the 64 vectors exactly with those sums. For a sum $x$ of an even subset $E$ write $q(x)=|E|/2\bmod 2$. Its polar form $b$ counts intersections modulo two and is nonsingular on even subsets modulo complement. There are $1+35$ zeroes and 28 ones.

The replay finds that each of the four line bits $B_i$ differs from $q(x)$ by an affine linear function. Their four signed sums all equal the same $8\sigma$ with $\sigma=\pm1$. Set

$$
M_{xy}=\frac{\sigma}{8}(-1)^{q(x+y)} .
$$

Character cancellation gives $M^2=I$. For a line bit $f(x)=q(x)+b(t,x)+d$, summing signs gives $\sigma=(-1)^{q(t)+d}$. If $P$ is the diagonal matrix of these signs, completing the square in $MPM$ gives its $(x,y)$ entry as

$$
\frac{1}{8}(-1)^{b(x,y)+b(t,x+y)+d+q(t)}=(PMP)_{xy}.
$$

This proves all the remaining braids. There are 506 positive and 253 negative choices of $\sigma$ among these 759 blocks.

All parts of $M$ preserve the reading $A$. This proves the eight off-line and four through-star commutations. The exchange of the signs of $z$ on just the odd readings gives $z^M=z\prod_{i\in m}s_i$.

## The signed block test

Here are the precise operators tested. Use columns. For binary labels write $g(A,B)=(A',B')=(LA,NA+L^{-\mathsf T}B)$. The 24 outside blocks, the six centered blocks, and $H$ all have this form. Write $r=e_a+e_b$ for the pair of lines exchanged in a block. Choose the linear bit vector $l$ and the translation $k$ by the table.

| Operation | $l$ | $k$ |
|---|---:|---:|
| Outside block, both lines off the origin | $r$ | $0$ |
| Centered block | $0$ | $r$ |
| $H$ | $0$ | $0$ |

Define

$$
F(A)=l\cdot A+\sum_{i<j} A_i A_j (Ne_i)\cdot(Le_j).
$$

The checked binary maps have $N^{\mathsf T} L$ symmetric with diagonal zero. Use the bit $F(A)+k\cdot B'$ on $d(A,B)\mapsto d(A',B')$. On the negative space take $A\mapsto A'+k$ with bit $F(A)$, tensored with the coordinate operator below. This is the same sign rule in two forms. Conjugating the operator $X_A D_B$ on the negative space gives $X_{A'}D_{B'}$ with central bit $F(A)+k\cdot B'$, by expanding $F$ on a sum. Here a mask subscript means the product on its selected indices. On the positive symmetric square use the ordinary symmetric square of the coordinate operator.

**Outside blocks and $H$.** Write $L^{-\mathsf T}c=\pi(c)+\delta(c)m$ with $\pi(c)\in C$. This gives the signed coordinate permutation $c\mapsto\pi(c)$ with bit $\delta(c)$. The replay verifies the following facts.

* Every odd label at $c$ maps to the aligned label at $\pi(c)$. Since $A'\cdot m=1$, we get $A\cdot c=A'\cdot\pi(c)+\delta(c)$. Thus the two signs in the odd exchange agree after transport.
* $W(LD,\pi(c))=W(D,c)$. Each nonzero even block goes to the eight-set permuted by $\pi$, with the same $\sigma$. Therefore the quadratic kernel agrees. At zero, if exactly one endpoint changes sign, the two short labels swap and the symmetric coordinate changes sign. This preserves the reflection.

It follows that $M$ commutes with each of these operators and hence with all their products. This gives agreement around loops for these specified actions. Each outside block on the 24 positions fixes eight and swaps eight pairs. Together they fix position zero and act transitively on the other 23.

**Centered blocks.** Use the sign $r\cdot c$ on the coordinate axes. We check that the prescribed block is exactly $M p_a p_b M$. Here $LA=A+(A\cdot m)r$, $L^{-\mathsf T} B=B+(B\cdot r)m$, and $r\cdot B'=r\cdot B$.

1. On odd readings $g$ carries the label for $c$ at $A$ to the one for $c$ at $A+r$. The checked equality $r\cdot B_A(c)=F(A)+r\cdot c$ gives both signs. On even negative readings $W(D,c)+W(D+r,c)=F(D)+r\cdot c$.
2. At zero a direct three-by-three product gives the identity when $r\cdot(c+d)=0$. When this bit is one, the two short labels exchange with a minus and the symmetric coordinate is negated.
3. On a nonzero even block $g$ translates $x$ by $t=[NA]$. The check gives $q(t)=F(A)$ and $r\cdot(B+B_0)=b(x,t)$. Conjugating the sign $r\cdot B$ by the quadratic kernel gives this same translation with bit $r\cdot B+q(t)$, by character cancellation.

Finally take the other two through lines $c,d$ and put $u=e_b+e_c$. The checked formulas give $g(u,0)=(u,e_d)$ with zero central bit. Therefore $[p_bp_c,M p_a p_b M]=s_d$. By the [fork identity](../../SETDimension/Directions.md#2-the-stars-commute) these are precisely the required four stars.

Run `python3 -B OnePoint.py` in this folder with Python 3.10 or later. The script uses the binary formulas of ThreeStrings and no supplied group representation. The choice of multiplicities and signed lifts is part of the construction. This is a local verification on all 196,884 dimensions.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
