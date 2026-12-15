# Two moves from thirteen points

*AI-generated research note · 15 December 2026 · For independent review*

Draw thirteen dots in a circle. Mark dots 0, 1, 3 and 9. Rotate the marks, one step at a time. Each pair of dots appears together exactly once. Call each set of four a line.

Choose a point and a line through it. Set both aside. **The twelve remaining points and twelve remaining lines give the 24 coordinates.** A rule for selecting eight at a time gives the binary Golay code. With these coordinates and twelve bits, we can calculate two generators of the Monster.

[Conway’s Y and the Coxeter group](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [What the lines force](../Calculations/Plane/LineRigidity.md) · [One-page rule sheet](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [Full formulas](../Calculations/Plane/FromFlag.md) · [Code and checks](../Calculations/Plane/README.md)

## 1. Try the two moves

$U$ rotates the plane. $X$ cycles three families of vectors at the chosen point and line. Start with a single entry equal to one. Apply $U$ and then $X$. How many times must you repeat the pair to get back to the start?

[Calculate in the browser](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane)

The calculator builds the two moves from the four marked indices. It uses all 196,884 coordinates with entries $0,1,-1$ modulo three. It loads no group elements or table of answers. The [Python implementation](../Calculations/Plane/fromflag.py) uses the same formulas.

The first returns for $U$ and $X$ are 13 and 3. Together they give 70. The last preset gives 59. A period divides the order of the group element, which divides the order of the group. [Eleven short words](../Calculations/Plane/witnesses.py) already show that the group order is divisible by all fifteen primes in [Ogg's observation](TwoMoves.md). This gives divisibility. It leaves open the reason these primes also occur in the arithmetic of elliptic curves.

## 2. Where Conway’s Y appears

The geometry here is exactly the projective plane over $\mathbb F_3$. Its incidence diagram has 26 nodes, one for each point and each line. Join a point to a line when the point lies on it. There are 52 edges.

**Conway’s $Y_{555}$ is an induced subdiagram.** Each arm has five steps. Counting the centre on each arm gives the other name, $M_{666}$. The circles below are points and the squares are lines. Follow the highlighted arm outwards.

![The three arms of Conway’s Y with the path from P0 through L0 and P1 to L12 highlighted.](figures/plane-y.svg)

The four highlighted nodes are $P_0,L_0,P_1,L_{12}$. Their first edge gives $X$. Their last edge gives $UXU^{-1}$. The middle edge joins them into the four-node path used in §8. Our rotation $U$ moves the entire plane. It generally moves the chosen Y to a different copy.

**What group does the diagram define?** In the Coxeter group every node is an involution. Adjacent nodes have product of order three and distinct unjoined nodes commute. The Coxeter groups of the Y and of the whole incidence diagram are infinite. Two classical presentations impose extra relations.

* For the Y, call the centre $a$ and the first two nodes on arm $i$ by $b_i,c_i$. The spider relation is $(ab_1c_1ab_2c_2ab_3c_3)^{10}=1$. This is the [Ivanov–Norton presentation](https://web.ma.utexas.edu/users/allcock/research/monstrous.pdf#page=4).
* On the full incidence diagram, [Conway and Simons](https://www.math.ru.nl/~heckman/Allcock%20ball%20quotient.pdf#page=3) deflate every chordless twelve-cycle. This means its generators act subject to the relations of the twelve successive swaps around a ring of twelve letters. The last swap can then be expressed using the other eleven.

In this drawing that last rule recovers the ten missing nodes in two rounds. The path along any two whole arms has eleven nodes. Close it with a twelfth. The three choices of arms give $P_3,P_8,P_{11}$. Seven more cycles suffice for the other seven nodes. [Check the actual cycles](../Calculations/Plane/YDiagram.md)

Both presentations give the **Bimonster**, $(\mathbb M\times\mathbb M)\rtimes C_2$, where the involution interchanges the factors. Even words give the two copies of the Monster together. The calculator uses **one factor of the even subgroup**. An individual point or line is an odd generator. A point followed by a line is even, so this product can be projected to a single Monster. Our $X$ is the projection of $P_0L_0$. [Norton's generators in Seysen's implementation](https://mmgroup.readthedocs.io/en/stable/api.html#mmgroup.bimm.Norton_generators) provide an independent comparison.

The distinction matters for the crayon test. The classical presentation explains the group names. The calculation below asks how much of a concrete matrix action the incidence relations already determine before either extra relation is used.

## 3. What the plane supplies

Write $P_r\in L_s$ when $r+s\in\{0,1,3,9\}$ modulo 13. Set aside $P_0,L_0$. Call the three other points on $L_0$ the points at infinity. For each remaining point select eight positions.

* At a point at infinity take the other two points at infinity and the six remaining lines through this point or $P_0$.
* At any other point take that point, all three points at infinity and the four lines through the point.

Two selections intersect in exactly four places. Add selections by cancelling repeated entries. The twelve independent selections give 4,096 different subsets. Their sizes are remarkably restricted.

| Size | 0 | 8 | 12 | 16 | 24 |
|---|---:|---:|---:|---:|---:|
| Number | 1 | 759 | 2,576 | 759 | 1 |

Each subset has two descriptions. It is a choice of twelve bits telling us which selections to add, and a pattern of signs on 24 positions. The two descriptions give very different ways to act on it.

## 4. Why the rotation needs three matrices

The rotation moves the point and line we set aside. We cannot implement it by permuting just the remaining 24 positions. Instead record pairs of points and the configurations of lines through points by operations on the twelve bits. A bit can be flipped, or its value can determine a sign. The order of those two operations changes the sign. That is the essential extra information in the [table of point and star operations](../Calculations/Plane/FromFlag.md).

Rotate those operations by one step. The same rotation determines all of the following.

* It permutes a distinguished list of 98,280 operations up to sign. Keep the signs to get a signed permutation $L$.
* Each operation in the list labels a line through the origin in 24 dimensions. Following just 24 independent lines determines an orthogonal matrix $R$ up to sign. Check it on every line.
* The rotation acts on the space with one basis vector per bit string. To calculate its matrix $S$, first find the image of the all-zero string by adding 64 signed basis vectors and dividing by eight. Flipping the bits then gives all the other rows.

In the last two cases the condition that thirteen steps give the identity fixes the sign. Use $R$ on symmetric matrices, $L$ on the short lines and $S$ and $R$ together on the tensor product. This gives

$$
 U=\operatorname{Sym}^2 R\;\oplus\;L\;\oplus\;(S\otimes R),
 \qquad 300+98\,280+4\,096\cdot24=196\,884.
$$

## 5. What the second move adds

The first move preserves each of the three spaces. The second sends vectors from one space into another. For example, for two coordinate positions $i,j$ let $A_{ij}$ be the symmetric matrix with its two off-diagonal entries there equal to one. Write $B_{ij}$ and $C_{ij}$ for the symbols of the lines through $u_i-u_j$ and $u_i+u_j$. The rule is

$$
 A_{ij}\longmapsto B_{ij}+C_{ij}
 \longmapsto B_{ij}-C_{ij}\longmapsto A_{ij}.
$$

Another family of cycles connects short lines to the tensor product. On each eight-element selection the same 64 by 64 signed Fourier matrix completes the definition. Its cube is the identity by an elementary sum over subsets. The [derivation](../Calculations/Plane/FromFlag.md) checks both the orientations and the sum.

**Why a Fourier matrix?** A bit flip gives a sign in one description and adds a subset in another. If the second move converts one operation into the other, then moving across a row of its matrix changes an entry by a prescribed sign. Once you know the first entry, you know the entire row. The rule for a point off the chosen line fixes the relative signs between rows. The cube fixes the last sign.

The [precise argument](../Calculations/Plane/Forced.md) assumes the cycles connecting the singleton lines to the tensor and requires the conjugated bit flips to act consistently on all three spaces. It derives the full action on the remaining 49,428 dimensions with one orientation convention. If we drop the sign requirement, changing the sign on a single symbol gives a counterexample.

**Finiteness is immediate.** Both matrices have entries modulo three and both are invertible. They act by permutations of a finite set of vectors. No existence theorem for the Monster enters this argument.

## 6. Why the signs matter

Reversing $X$ passes all thirteen local order tests for the point-line diagram. But there are two ways to compute the sign attached to a point. Calculate it from the four points on a line, or calculate it at another point and rotate. For the reversed move, the answers differ at point zero. [The signed test](../Calculations/Plane/Signs.md) detects the error. Replacing a generator by its inverse leaves the generated group unchanged, so a group order check could never settle this convention.

The code and the point operations can be motivated by incidence. The choice of short lines and the rule for $X$ use substantial ideas of [Norton](https://qmro.qmul.ac.uk/xmlui/bitstream/handle/123456789/8484/Farooq_A_PhD_final.pdf), Conway and [Seysen](https://arxiv.org/pdf/2002.10921#page=20). Under explicit locality and symmetry hypotheses a [restricted search](../Calculations/Plane/shears.py) recovers the bit table up to conjugacy. It takes the short lines and the second move as given. We have no proof that bare incidence forces these choices.

## 7. What two commuting lines determine

Here is the new step. Imagine erasing every entry of the 759 Fourier matrices, and even the small cycles involving pairs. Keep the rotation and bit operations, the 24 fixed diagonal units and the cycles joining singleton lines to the tensor. Require the second move to be an isometry of order three satisfying the local point and star relations.

**Can the erased entries be recovered?** The [proposed proof](../Calculations/Plane/LineRigidity.md) gives a positive answer up to a common change of basis. In particular the compatibility used in §5 follows in the recovered coordinates.

The key is to take two lines. They commute in the incidence Coxeter group. With $x=P_0L_0$, $p=P_0P_{-j}$ and $y=P_{-j}L_j$, cancellation of the point symbols gives
$$
 x^{-1}p y=L_0L_j=L_jL_0=y^{-1}p x.
$$

In one order we can read an unknown entry. In the other order we can often calculate it from the part of the action we kept. Doing this on the rotated copies determines all entries between labels that can be rotated to singletons. At most four of the 64 labels in any one block remain. Orthogonality and the point relations reduce the remaining choices to signs. Comparing the two lines once more connects these signs along the rotation.

**Why the qualification about coordinates?** Keep the small pair cycles in their original orientation. Exactly 64 matrices pass the tests. There is a simple description of their differences. The 13 lines make 78 unordered pairs. Under rotation, the pairs fall into six classes according to their separation on the circle. Each class gives thirteen coordinate symbols whose signs can all be changed together. These changes commute with the first move. Every word relation survives, and all 64 descriptions give the same group up to conjugacy.

[How the 78 coordinates arise](../Calculations/Plane/OrbitSigns.md) · [The reconstructed pair cycles](../Calculations/Plane/PairGram.md) · [Checks and counterexamples](../Calculations/Plane/README.md)

This is a computer-assisted argument for review. The remaining question is why to impose the given cycles and fixed diagonal in the first place. Dropping the diagonal condition permits an inequivalent representation.

## 8. How much of simplicity follows?

There is a particularly useful sign $z$. It negates the tensor part and fixes the rest. **Any normal subgroup containing this sign contains both moves.** Here is the argument in outline.

The point operation $p_1$ can itself be made from the two moves. Put $x=X$ and $y=UXU^{-1}$. The four nodes of a path in the plane suggest [the five-letter identity](../Calculations/Plane/PointWord.md)

$$
 p_1=xyx^{-1}y^{-1}x.
$$

Rotating and taking the local star operations gives the full group $Q$ of signed translations and phases. Conjugating a bit translation by $X$ gives a [coordinate sign change](../Calculations/Plane/SignLift.md) $Y$. Starting with a conjugate of $z$, two lists of twelve conjugates under $U$ and $Y$ have binary rank 24 modulo the central sign of $Q$. So killing $z$ in a quotient kills every element of $Q$ and also $Y$.

Now $(UY)^{12}=U^{13}=1$. In the quotient the order of $U$ divides both 12 and 13. Likewise $(p_2X)^2=X^3=1$ kills $X$. [The calculation](../Calculations/Plane/Normal.md) uses the two moves alone.

The hard case is a normal subgroup meeting $Q$ trivially. Our [proposed centralizer argument](../Calculations/Plane/Comparison.md) addresses this with a count of orbits and a recovery of coordinates from intersections of sets of short lines. It uses published local group facts and external software. This part needs further review.

## 9. Which group did we construct?

There is a separate, more direct check using the existing Monster. One signed change of coordinates matches **both** generators with [the Norton pair](TwoMoves.md). We compared their images on every basis vector, giving 393,768 full vector comparisons. With the established representation and subgroup results, this identifies the group as the Monster. [Details and dependencies](../Calculations/Plane/Comparison.md)

The rule sheet fits on one page. It gives a finite group one can compute with. The proof of identification, the proposed independent route to simplicity and the [full order calculation](Crayon.md) take much more space. The compatibility calculation reduces the assumptions for the second move. The fixed diagonal and the cycles linking singleton lines to the tensor are still inputs.

[Independent approach using twelve-cycles](../Calculations/Plane/Singer.md) · [Questions for review](Review.md)
