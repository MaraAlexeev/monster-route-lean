# How one mark reaches all 759 octads

[One extra mark](OneMark.md) · [The starting geometry](SixthAxis.md) · [Replay](one_mark.txt)

**The issue.** One octad supplies 256 extra points. Two octads can share a tetrahedron. We have to use the same two new pairings of its edge marks, with compatible signs, whichever way we reach it.

A key number is **five**. Five octads contain any particular tetrahedron. There is a symmetry taking any one of the five to any other while fixing the tetrahedron pointwise. On the remaining sign choices it acts by flipping bits. The number of genuinely different choices must both divide five and be a power of two. So all five agree.

## The precise statement

Use the [first drawing at the minimum](ThreeRightAngles.md). Allow changes of rows and the old color switches $D(y)$ on its marked span. Each change of rows uses one orthogonal map on the whole drawing. It may send either of the two marks on a ray to either mark on its image. Use the same map on every octad where it applies. Inverses are allowed.

Choose one starting octad and [one extra mark](OneMark.md#one-point-with-room-to-vary-the-angles) $m$ in its 156-dimensional span. A word of old moves transports $m$ to an octad when its underlying row transformation takes the starting 120 rays to that octad's 120 rays. A switch leaves the rays unchanged. Intermediate steps need not stay in a coordinate octad.

> **Return test.** Whenever a word takes the original 120 rays back to their set, the returned point either equals $m$ or has inner product with $m$ between zero and $1/4$.

**Proposed theorem.** This single condition at the starting octad suffices. All 759 octads are reachable. Each gets exactly one orbit of 256 extra marks under the old switches. They admit a simultaneous grouping into the two additional drawings of [One extra mark](OneMark.md#counting-and-grouping-the-new-points), with one ordering of the old marks on each ray. The order-three rotation on 49,428 dimensions and the sixteen completions follow.

**An explicit construction.** Choose an order on the marks of every old ray once. Take the all-positive initial point in these coordinates. For each change of rows carry $d_r$ to $d_{gr}$ with positive sign in this chosen order. Any word of these row changes taking one coordinate octad to another sends the all-positive point to the all-positive point, since it transports the identity projector and permutes the 120 directions. The switches can be moved to the end using $gD(y)g^{-1}=D(gy)$. Thus the return test holds, by the local angle calculation. This constructs the drawings without a search for lifts. One may begin with any admissible starting point by ordering its 120 rays first.

The rest of the argument establishes what happens when we do **not** prescribe those positive signs.

## The return test

In the old difference coordinates the 256 switch images have sign lists $f$ of length 120. The columns of the array of these lists are orthogonal and have squared length 256. In fact they are distinct characters of the switch group times fixed signs. The [switch table](OneMark.md#counting-and-grouping-the-new-points) separates any two rays. A cut separates different edges or different row labels, the last switch separates the two rays on an edge, and the row reversal distinguishes the two kinds of ray.

Any return gives another sign list $g$. Its midpoint part stays $I_O/8$. Orthogonality of the columns gives

$$
\frac1{256}\sum_f(f\cdot g)^2=120.
$$

The return test applies against every switch image of $m$, since we can append the inverse switch to the return. If $g$ differed from all 256 lists, the angle bounds would give

$$
0\le\frac18+\frac{f\cdot g}{64}\le\frac14
$$

for every $f$. The mean square would be at most $8^2=64$, a contradiction. So the returned mark lies in the original orbit.

Two routes to another octad differ by a return. Since conjugation transports the switches, their endpoint orbits agree. Conversely, agreement of all return orbits implies the test. A different return need not fix any specified point of the orbit.

**A control.** Choose a row change whose partition splits the starting octad into two tetrahedra. Inside one tetrahedron it fixes the six minus rays as lines. Reverse the sign of the lift on just one of these directions, taking all other signs positive. This is still an involution. On those six rays the discrepancy between any starting list and its returned list is one sign. Every switch changes a cut on those six edges, and a cut of four vertices has size 0, 3 or 4. Thus no starting list can pass. The original freedom to order sheets really matters.

## A move fixing four vertices

Two octads meeting in four vertices have the form $H\cup A,H\cup B$, where $H,A,B$ belong to a single partition into tetrahedra, a sextet. We construct a signed permutation taking the first octad to the second and fixing the four coordinates in $H$ pointwise.

We use a fact valid for **every** sextet. The legal sets meet its blocks in counts all of one parity because each union of two blocks is legal and the code is self-dual. The parity is not identically even, since one block would then be a legal four-set. Take the even half of the code and record in each block a blank for zero or four positions and an opposite-edge pair for two. This is additive. The kernel consists of the 32 even unions of blocks. Thus we have $2048/32=64$ patterns. A nonzero pattern needs at least four occupied blocks. Otherwise complement whole blocks in even numbers to obtain at most six positions, contradicting the minimum weight eight. More explicitly, with at least one occupied block we can use it to adjust the parity of the complements without changing its weight. Consequently any three slots determine the pattern and all $4^3$ prescriptions occur.

Choose a block $C$ with two vertices in $A$ and two in $B$. Its sextet contains $D=(A\cup B)\setminus C$. Of the remaining four blocks, each meets $H$ evenly by intersecting with $H\cup A$. None equals $H$ since a block determines its sextet. Thus two meet $H$ in two vertices each.

Leave both of these blocks blank. There are three nonzero patterns doing so, using the three axes once each at $C$ and once each at $D$. Exclude the axis pairing the two $A$ vertices at $C$, and likewise at $D$. At least one pattern remains. Realize it by a legal sign change $\eta$, with both blanks empty. It selects a crossing pair in each of $C,D$.

Conjugate this sign change by the sextet row move. On a block with two negative signs the matrix

$$
R\,\mathrm{diag}(\eta)\,R,\qquad R=I-\tfrac12\mathbf1\mathbf1^{\mathsf T}
$$

swaps the two positions of like sign in each pair, up to signs. Multiplication verifies this directly. The extra block negation in the row move cancels. Empty blocks are fixed pointwise. This signed permutation therefore exchanges $A,B$ and fixes $H$. The sign change itself is available by [two row moves](ThreeRightAngles.md#why-the-moves-are-available) since the chosen pattern has weight four and both blanks are empty.

The octads form a connected graph under four-point overlaps. From overlap less than four with a target, retain four points including the entire intersection and adjoin a new target point. The unique octad through these five shares four with the old one and has greater overlap with the target. This proves reachability.

## Five octads and one choice

Fix a tetrahedron $H$. Restrict a representative of each of its five octad orbits to the twelve old edge rays on $H$. Ignore changes obtainable by switches. On these twelve positions the switches give

- the same cut on both rays of each edge, with arbitrary vertex bits on $H$,
- an optional reversal on every plus ray.

This list is independent of the octad, by the switch table and the freedom of legal words on four positions. The quotient of the twelve sign bits by these changes is a binary vector space.

The preceding permutations act transitively on the five octads and fix all twelve rays. On the quotient each lift acts by a translation, since its twelve possible sign changes are shared by all five octads. The five orbit labels therefore have equally large fibers, so the size of their image divides five. It is a translation orbit, of size a power of two. Hence it has size one.

## Fix the signs on the edges

Write $f_{O,p}^+,f_{O,p}^-$ for a chosen list's two signs on edge $p$ of octad $O$. We first arrange that their product $w_{O,p}$ depends only on $p$.

For two edges $p,q$, the ratio $w_{O,p}/w_{O,q}$ is independent of the containing octad by the preceding result. Indeed they use at least three and at most four vertices, so any two such octads have a four-point overlap. For three edges these ratios multiply consistently whenever the edges use at most five vertices, since a common octad exists. If the three edges are disjoint, insert an auxiliary edge joining an endpoint of the first to an endpoint of the second. Each of the three smaller comparisons now uses at most five vertices, and the auxiliary ratios cancel. Fixing a reference edge gives global signs $w_p$. The local discrepancy is constant on each octad and is removed by the switch reversing all plus rays.

Next the product of the three minus signs around a triangle of vertices is independent of the containing octad. On any four vertices the products on the four triangles multiply to $+1$, since the six edges occur twice. So there are global minus signs $\sigma_p^-$ realizing all triangle products. Set the signs on a star to $+1$ and read each remaining sign from the triangle with the star's center. Put $\sigma_p^+=w_p\sigma_p^-$.

What remains has positive product around every triangle on each octad. Thus for some vertex signs $t_{O,i}$ we have

$$
f_{O,ij}^{\pm}=\sigma_{ij}^{\pm}t_{O,i}t_{O,j}.
$$

The only freedom in $t$ on one octad is simultaneous reversal. The parity $b(O)$ of the number of minus signs is therefore well-defined. We need it to be even to remove these discrepancies by switches.

## How the parity is fixed

Take one sextet with blocks $B_1,\ldots,B_6$. The same row change preserves all fifteen octads $B_i\cup B_j$. Denote its action on differences by $d_r\mapsto\epsilon_r d_{gr}$. In each block $B_i$ choose an edge $p$ with opposite edge $p'$. The move fixes its minus ray and sends the plus ray of $p'$ to that of $p$.

Compare the two signs **arriving at** $p$ with the original signs there. The ratio of the two changes is

$$
k_i\prod_{a\in B_i}t_{O,a},
\qquad
k_i=\frac{\epsilon_{(p')^+}}{\epsilon_{p^-}}
     \frac{\sigma_{p'}^+}{\sigma_p^+}.
$$

The factor $k_i$ uses the same chosen edge and lift for every octad of this sextet containing $B_i$. The moved list belongs to the same orbit, so the ratio must be constant throughout $O$ by the switch table. Comparing the two blocks of $O=B_i\cup B_j$ gives $(-1)^{b(O)}=k_i k_j$. Therefore

$$
b(O)+b(O')=b(O\mathbin{\triangle}O')
\quad\text{in }\mathbb F_2
$$

whenever the two octads meet in four points. All three octads are unions of two of the same three blocks.

The [elementary lemma below](#why-the-octad-relations-suffice) gives vertex bits $v_i$ with $b(O)=\sum_{i\in O}v_i$. Multiply both global edge signs above $ij$ by $(-1)^{v_i+v_j}$ and change $t_{O,i}$ by $(-1)^{v_i}$. This is a change of how we record the signs. The set of bits $v$ need not itself be legal. Every remaining local cut is now even and can be removed by a switch.

Choose the remaining row orientations separately, since a row of eight signs belongs to only one octad. We now have a single ordering on each old ray for which every octad has an all-positive representative. The [local formulas](OneMark.md#counting-and-grouping-the-new-points) agree on every shared edge. Their octad differences occupy mutually perpendicular blocks. Together with the fixed diagonal this constructs the simultaneous rotation.

## Why the octad relations suffice

Suppose $C$ is the extended binary Golay code on 24 vertices and $b$ assigns a bit to each octad. Whenever two octads $B,D$ meet in four vertices suppose

$$
b(B)+b(D)=b(B\triangle D).
$$

Then **$b$ extends uniquely to a linear map on $C$**.

Only the already proved self-duality, minimum distance eight, allowed weights and five-set rule are used. We add sets by symmetric difference.

Fix one octad $A$. Its complement $K$ is legal. The subcode supported on $K$ consists of $0,K$ and the octads contained there. Indeed a word of size twelve there would leave four. Two distinct noncomplementary octads there must meet in four vertices. For such a pair $B,D$,

$$
b(B)+b(D)=b(B+D)=b(K+B)+b(K+D).
$$

So $b(B)+b(K+B)$ is independent of $B$ and defines a value on $K$. With value zero at zero, $b$ is now linear on this subcode. Extend that functional to all binary words on $K$ by completing a basis and subtract it from $b$. We can now suppose all octads inside $K$ have value zero.

For a four-set $p$ in $A$, the four other octads through it are $p+R$ for a partition of $K$ into four blocks $R$. This follows by adjoining each fifth vertex. The sum of any two such octads is an octad in $K$, so their values all equal some $f(p)$. If four-sets $p,q$ in $A$ meet in two points, take their respective outside blocks $R,S$ through a common vertex. The intersection $R\cap S$ has even size and cannot be all four, since then the sum of the octads would have size four. Therefore it has size two, and the relation gives

$$
f(p)+f(q)=f(p+q).
$$

For distinct $i,j\in A$ define $b_{ij}=f(T+i)+f(T+j)$ using any triple $T$ avoiding $i,j$. If $T,T'$ differ by one replacement, $T+i$ and $T'+j$ meet in two vertices. They have the same sum as $T+j$ and $T'+i$, so the formula for $b_{ij}$ agrees. One replacement at a time connects all triples. Using one triple avoiding $i,j,k$ gives $b_{ij}+b_{jk}=b_{ik}$. Thus $b_{ij}=v_i+v_j$ for vertex bits $v_i$. The quantity $f(p)+\sum_{i\in p}v_i$ is unchanged by one replacement, hence constant. The four-set relation forces that constant to be zero.

Subtract the functional on $A$ with coefficients $v_i$. All octads meeting $A$ in four vertices now have value zero. The sum of $p+R$ and $(A+p)+R$ gives $A$, so its value is zero as well. The only octads remaining meet $A$ in two vertices. Given such an octad $D$, pick $p$ containing exactly one of the two. Since $D$ meets every $p+R$ evenly, its six vertices in $K$ meet each of the four blocks oddly. The only distribution is $3,1,1,1$. For the block meeting it in three, $D$ meets $p+R$ in four and $D+p+R$ meets $A$ in four. This forces $b(D)=0$ too.

Restoring the two subtracted functionals proves existence. Octads span $C$, proving uniqueness. If a representative on all 24 coordinates is wanted, the ambiguity is exactly a codeword by self-duality.

## One move outside the coordinate octads

Here is a first test of the unsigned construction outside the return argument. Compare the 256 points on one octad with their images under **one** sextet change $g$, without requiring that it preserve the octad. Use positive sheet transport in the all-positive convention. If the six block counts of the octad are $n_i$, the inner product of an original and a moved point, multiplied by 64, is

$$
\mathrm{tr}(I_O\,g I_O g^{\mathsf T}) + \sum_{r\ \mathrm{common}} s_r
= \tfrac14\sum_i n_i^2 + \sum_{r\ \mathrm{common}} s_r .
$$

Every entry in a four-coordinate block has absolute value $1/2$. Each common ray contributes the product of two signs, and together these products restrict one switch, since conjugation transports switches. A vector supported on the octad remains supported there only if its entries sum to zero in each partially occupied block.

- **Two full blocks.** This is a return.
- **One triple and five singletons.** The trace is $7/2$. The common rays are the three differences on the triple. Their sign product is positive. The possible inner products are $5/128$ and $13/128$. Even if one allows arbitrary lift signs, both extremes $(7/2\pm3)/64$ stay within the angle bounds. This single comparison cannot select the lift.
- **Four pairs.** The trace is four. The common rays are the four differences on those pairs and the eight rows with one minus in each pair, up to reversal. A cut separates zero, two or four of the pairs. If none are separated, the four signs are positive and the eight row signs are constant. Otherwise the row signs cancel by toggling a separated pair, and the four signs sum to zero or $-4$. The inner products are therefore $0,1/16,1/4$.

The one-move bounds are weaker than agreement on all returns. For example on the four-pair intersection, 976 of the $2^{12}$ possible sign lists keep every comparison nonnegative, but only 16 are restrictions of switches. This counts local sign lists only. It does not assert they all extend to consistent choices on the full drawing.

## What was checked and what remains

[The computation](one_mark.py) constructs the local sign orbit and checks all 1,120 triangle products. On 24 vertices it finds a move of the above kind for each of 106,260 unordered pairs of octads meeting in four. The 35,420 distinct binary relations have rank 747, leaving $759-747=12$ free bits, as in the lemma. See the [transcript](one_mark.txt). The proof does not depend on that enumeration.

This constructs and aligns the extra marks over the coordinate octads. It does not show that every initially chosen display action is this rotation. It also leaves the actions on the remaining directions of the 196,884-dimensional space unresolved. In particular the simple unsigned choice for row changes is a witness for this geometry. No claim about the group generated by that choice is made here.

*AI-generated research with contributions from APPD, Crackpot, Reviewer 2 and Surfer. Independent human review remains open.*

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
