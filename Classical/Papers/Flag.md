# Two moves from thirteen points

*AI-generated research note · 15 December 2026 · For independent review*

Draw thirteen dots in a circle. Mark dots 0, 1, 3 and 9. Rotate the marks, one step at a time. Each pair of dots appears together exactly once. Call each set of four a line.

Choose a point and a line through it. Set both aside. **The twelve remaining points and twelve remaining lines give the 24 coordinates.** A rule for selecting eight at a time gives the binary Golay code. With these coordinates and twelve bits, we can calculate two generators of the Monster.

[The opposite point](#antipode) · [The cube shortcut](#cube) · [One pair and 81 positions](#one-pair) · [Five-switch proposal](#five-switches) · [Why four coordinates?](#one-triangle) · [Two paths to the same exchange](#two-frames) · [Conway’s Y and the Coxeter group](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [What the lines force](../Calculations/Plane/LineRigidity.md) · [One-page rule sheet](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [Full formulas](../Calculations/Plane/FromFlag.md) · [Code and checks](../Calculations/Plane/README.md)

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

The rest of this section concerns the presentations. Sections 3–9 ask how much of a concrete matrix action the incidence relations determine before we use either extra relation.

### Two paths to the same exchange {#two-frames}

**What does deflation say in the picture?** Take four points $A,B,C,D$ with no three on a line. Draw the route $A,B,C,D$. The lines $AC$ and $BD$ meet at $O$. Each of these lines has a fourth point, marked $C'$ and $B'$ below. They give a second route $A,B',C',D$.

![Two routes with the same endpoints. In the second drawing, each circle is a point and each square is the line joining its neighbors.](figures/two-frames.svg)

Each route gives seven switches, four points and the three lines joining successive points. Both routes can flip $A$, flip $D$, do both, or do nothing. This already gives four common operations. We assume the switches have not all collapsed to a single involution.

**What if the two routes have even one more operation in common?** Then they have exactly 24. In particular, the very same operation exchanging the switches at $A$ and $D$ can be built along either route. This is equivalent to deflating this ring. The exchange acts on group generators by conjugation. It cannot be a projective symmetry of the drawing, since it fixes the other four points, which determine a projective transformation uniquely.

**The shortest version uses two colors.** Give $A$ to the upper route alone and $D$ to the lower route alone. We now have two disjoint strings of six switches each.

> **The two-color rule.** On each chordless twelve-node ring, require that some operation other than the identity can be made using either color alone.

Here is why this is enough. Analyze each string separately. We can already describe the swaps within one string. The question is whether two sequences, one of each color, give the same element of the group.

1. Draw a counter in each gap between switches. A string of six switches acts as the six adjacent swaps on its seven counters. An operation available on both strings commutes with the four inner switches of the first string, since each of those commutes with every switch of the second.
2. The four inner swaps permute the five middle counters. The only nonidentity operation on seven counters commuting with all of them exchanges the two ends.
3. Make this end swap by the second route. Use the last five switches of the first route to bring the far end back beside the first. Conjugating the end swap this way recovers the first switch using only the other eleven.

The eleven switches form a path on twelve counters. The recovered switch commutes with all nine inner swaps, so it must exchange the two ends. This is exactly the closing rule for a ring. Conversely, once the ring closes this way, both strings can exchange their common end counters. [Full proof, including why four becomes 24](../Calculations/Plane/TwoFrames.md)

**What remains unexplained?** The two-route rule is an extra condition. A finite example respecting every symmetry of the plane fails it on all 468 rings. A second example passes on exactly one. These [counterexamples](../Calculations/Plane/TwoFrames.md#6-two-counterexamples) show why testing a single ring requires a symmetry argument. What could force such an overlap independently of the desired group?

### Can we close a triangle without adding a coordinate? {#one-triangle}

Choose three noncollinear points $A,B,C$. Take the five switches

$$
 A,\quad AB,\quad B,\quad BC,\quad C .
$$

They act like the five adjacent swaps of six counters. Add the line $AC$ to close the triangle. How many coordinates do we need to calculate with these six switches?

Allow any field. Each switch may act by a linear transformation followed by a translation. Different operations must give different maps. Only the group of this one triangle needs such a description.

> **Try the smallest possible dimension.** The five switches already require four coordinates. Ask that four still suffice when we add the sixth.

![The path ABC with its closing line AC and an extra point C prime. In the full ring the same line closes three triangles.](figures/three-triangles.svg)

**Why three appears.** Write a number in each of six places. In a convenient model the first five switches permute them. The sixth exchanges the ends and transfers one unit between them. Such transfers preserve the sum, leaving five independent coordinates. The [affine argument](../Calculations/Plane/TriangleDimension.md) shows that in every faithful four-dimensional model the transfers must act by translations, and that the first five switches permute their labels by conjugation.

To fit in four, one more direction has to disappear. Which one? If a change with two unequal entries disappears, swap those entries and subtract. We have lost a transfer between two places. Permutations would then lose every transfer. The only possible direction is therefore **adding the same amount everywhere**.

Adding one in all six places must preserve the sum. That requires $6=0$, leaving arithmetic in characteristic two or three. The extra point $C'$ on $AC$ rules out two. In characteristic two, transferring a unit in each of three disjoint pairs would add one everywhere. The product would be trivial. The commutation and braid rules at $C'$ contradict that equality. The [short proof](../Calculations/Plane/TriangleDimension.md#the-outside-switch-rules-out-two) uses the extra point only to test a relation.

**What happens in characteristic three?** Number the six switches around the triangle from 0 through 5. Play $0,5,2,1,4,3$ four times. Before removing the common direction, the net change is

$$
 (1,-2,1,-2,1,1).
$$

Every entry is one modulo three. Removing the common direction makes this operation the identity. That gives precisely the extra relation in [Soicher’s presentation](https://webspace.maths.qmul.ac.uk/l.h.soicher/simonandthemonster.pdf#page=25).

**Back to the two paths.** In the lower drawing the line $AC$ closes three triangles. If four coordinates suffice separately for $ABC$, $CDC'$ and $AB'C'$, a [direct calculation](../Calculations/Plane/TriangleCertificate.md) proves that both paths can make the same exchange. Their intersection has 24 elements. The calculation uses only the three fourth powers and the diagram rules. It still takes a long sequence of steps. For the full plane, [Soicher’s theorem as described by Norton](https://www.academia.edu/171380475/Some_computations_in_the_Monster_group_and_related_topics) lets us start with just **one** triangle.

**Where the choice enters.** We chose to minimize the number of affine coordinates. Allow five and there is a [finite counterexample](../Calculations/Plane/TriangleDimension.md#allow-a-fifth-coordinate-and-the-conclusion-fails) on the whole plane in which the two paths share only the original four operations on every ring. A second [construction with seven mirrors](../Calculations/Plane/SevenMirrors.md) gives the same small triangle group and explains why the mirror picture loses information when extended. What property of the plane could justify identifying a simultaneous change in all six places?

### Can five switches detect a moved point? {#five-switches}

**[Read the two-page proposal (PDF)](https://maraalexeev.github.io/monster-route-lean/five-switches.pdf)** · [Verification code](../Calculations/Plane/five_switches.py) · [How to run it](../Calculations/Plane/README.md#five-switches)

Take a point on the closing side of the [triangle above](#one-triangle), distinct from both endpoints. Its switch commutes with the five switches along the open path. Conjugate it by any word in the six triangle switches.

The proposed rule asks that every changed position have a product of order three with at least one of the five original switches. The draft argues that two particular moves suffice to test this rule and that it gives exactly 81 positions. The counterexamples show why the rule needs an independent geometric justification.

### Can two steps replace three? {#cube}

**Draw one cube.** Call the extra switch $P$ and the closing side $x$. Join $P$ to the position obtained by applying $x$. Draw every image of this edge under the triangle moves. A step follows a drawn edge.

Walk along the five switches in order. Call this operation $g$. Take the closing switch and its images after two and four such walks. These three moves commute. Apply any subset of them to $P$. That gives the eight corners of a cube. Apply all three to reach the opposite corner $Q$.

![The three green edges lead from P to the opposite corner Q. A two-step shortcut through R is shown in gold.](figures/cube-shortcut.svg)

> If there is even one position $R$ joined to both $P$ and $Q$, the five switches detect every moved position.

**Why test this pair?** The switches at $P$ and $Q$ already have product of order three. That suggests a geometric question. Are two switches related so closely by multiplication also close in the drawing? For this one pair, a yes forces the answer for every such pair.

**Why the shortcut matters.** Each step adds one in one of six places and subtracts one in another. The three green steps use all six places. Any two steps leave at least two places untouched. So if the routes end together, two different records of the moves must represent the same position.

The green route gives $(1,-1,1,-1,1,-1)$. The records can differ only by a common shift, since swapping unequal discrepancies and subtracting would erase a transfer. At an untouched place the shift is $1$ or $-1$. Take it to be $1$ by reversing signs if necessary.

Look at the three places marked $-1$. Two steps make only four unit changes, so at least one of those places was changed at most once. The discrepancy there is $-2$, $-1$ or $0$. It has to count as $1$. That leaves counting modulo two or three. Modulo two, a constant shift would identify the opposite corners. The [three commuting moves](../Calculations/Plane/Cube.md#six-places) rule that out.

So we must count modulo three and identify records differing by a common shift. Now a two-step route is easy to draw. Its record is $(0,1,0,1,0,-2)$. Subtract it from the green route and we get exactly the displacement of [Soicher’s fourth power](#one-triangle).

This explains detection. A changed position cannot have six equal entries. Somewhere two neighbors differ, and swapping them detects the move. The [smallest drawing that preserves turns](#antipode) gives one reason to expect this shortcut. The choice of cube matters. A [counterexample](../Calculations/Plane/Cube.md#why-the-cube-must-come-from-the-switches) has a shortcut across a different cube and fails detection.

### Is there just one opposite point? {#antipode}

Why should the two routes across the cube agree? Here is a way to get that equality by solving a different drawing problem.

Cut the triangle’s hexagon at any of its six switches. The five remaining switches permute six places. For each cut, group together the operations that differ only by a preliminary permutation along that path. Draw the six groups containing the identity as a hexagon. Add all its images under the triangle moves. The [calculation with the six cuts](../Calculations/Plane/Antipode.md#why-there-are-six-directions) gives an easy way to draw the result.

Write down six integers. In one step add or subtract one in any place. Adding one everywhere leaves the position unchanged. The sum modulo six tells us which cut we are looking at. Keep the six marks, all twelve first steps and the symmetry under translations and permutations.

> Make the smallest drawing in which you can still tell going straight from turning a corner.

Start along an edge. A turn gives two routes to the same endpoint, since you can take the steps in either order. Require exactly one continuation, apart from going back, for which there is no second route of two steps.

![A turn belongs to a square. A straight continuation has a unique middle point. In the smallest drawing all twelve routes reach Q after three straight steps.](figures/antipode.svg)

**The smallest drawing has a common opposite point.** Counting modulo two would make two steps in any one place give the same result as two steps in any other. That destroys the distinction. Modulo three we can keep the six residues up to a common shift, provided we also remember whether the sum was even or odd. The [minimum proof](../Calculations/Plane/Antipode.md#why-the-minimum-is-sharp) shows that this is the unique smallest choice. It has 486 vertices, 81 for each cut.

Now walk straight for three steps. Every choice restores all the residues and flips the parity. That is why all twelve paths meet.

**Back to the cube.** Three increases in place 2 and three decreases in place 4 have the same endpoint. The difference of the two records, after subtracting one everywhere, is $(-1,2,-1,2,-1,-1)$. Up to sign this is exactly the difference between the two routes across the cube. It also makes [Soicher’s fourth power](#one-triangle) the identity in the triangle group itself. The distinction matters because [fixing one outside switch](../Calculations/Plane/AcrossTriangles.md) alone can leave a nontrivial group element.

**What remains a choice?** The plane pairs each vertex with its opposite side. This gives an opposite *type* of cut. It does not specify which copy to reach. We chose to minimize the drawing while preserving its two-step structure. Even making every straight track close in six steps [can give six different halfway points](../Calculations/Plane/Antipode.md#two-ways-to-get-the-wrong-answer).

[Read the proof and counterexamples](../Calculations/Plane/Antipode.md) · [Another symmetry that interchanges steps and square diagonals](../Calculations/Plane/Redraw.md) · [Reproduce the checks](../Calculations/Plane/README.md#six-directions)

### One pair determines all 81 positions {#one-pair}

Here are two more ways to specify the geometry that makes detection work. Both add a condition to the incidence rules of the plane. Neither mentions the Monster.

**The first rule uses triples.** Make a list. Start with the six triangle switches and the extra switch. Include their images under every sequence of triangle moves. If two positions $u,v$ of the extra switch have product of order three, each changes the other into the same third switch, $uvu=vuv$.

> Require that the third switch already be on the list.

Why might this be natural? Think of the switches as reflections. Two mirrors meeting at 60 degrees determine a third by reflection. We ask whether the triangle already supplies that mirror. In the smallest failed example the list contains 62 switches. Just **one** is missing.

The [triple argument](../Calculations/Plane/CloseTriples.md) first forces arithmetic modulo three. Six entries with sum zero give 243 positions. Adding one to every entry preserves the sum. Should the resulting positions count as different? If so, an ordinary swap fails to commute with 188 switches on the list. Completing triples forces the extra switch to have the same count. But cycling five of the six places groups these switches in fives with at most two exceptions. **188 leaves remainder three.** So the three ways of adding a constant describe one position. This leaves 81. Any changed position has unequal entries somewhere along the path, and the swap between two unequal neighbors detects it.

**The second rule uses six-point lines.** Treat the positions as points. Delete one endpoint of the closing side from the hexagon. The five remaining switches move the extra point through six positions. Call those six a line, and draw all its images under triangle moves. Two distinct points are neighbors if they share a line.

> Find just one pair of non-neighbors with at least seven common neighbors.

The [one-pair proof](../Calculations/Plane/OnePair.md) shows that seven suffice and six do not. Once such a pair exists, **every** pair of non-neighbors has twelve common neighbors. The resulting picture is the [van Lint–Schrijver geometry](https://ir.cwi.nl/pub/9913/9913D.pdf#page=7).

![The common neighbors of zero and (1,1,−1,−1,0,0) occupy two rows before common shifts are identified and all six rows afterwards.](figures/one-pair.svg)

Start at zero. Add one at the row number and subtract one at the column number. A dot means the result is also a neighbor of $(1,1,-1,-1,0,0)$. On the right we can add a constant to that target. This cycles the roles of the three pairs of entries and gives eight more dots.

[From one triangle to the whole plane](../Calculations/Plane/AcrossTriangles.md) explains which other switches must be checked to get the shared exchange. [Four examples](../Calculations/Plane/README.md#five-switches) show what can go wrong.

### Why the spider relation follows {#from-frames-to-spider}

The connection between the two classical presentations is known. Our [proposed argument](../Calculations/Plane/RingReflection.md) follows it using the geometry of the plane before identifying the group. It has two steps.

**First, construct a half-turn in two ways.** Choose a line at infinity and an origin off that line. In the remaining nine-point plane, the half-turn exchanges the other two points on every line through the origin. There is a construction using points and a dual construction using lines. To show they agree, we use the same end swap along two paths. On a second ring, that swap is part of a reflection. By tracing its action on two nearby paths, we show that the reflection fixes a particular line outside the ring. Factoring the reflection into three reversals gives the missing equality in a six-node diagram. This is where we use deflation.

**Then use a triangle.** Three successive half-turns about the vertices of a triangle give another half-turn. Doing this twice fixes the plane. There is a subtlety. A word that fixes all the labels might still be a nonidentity element in the centre of the group. A [calculation with the three arms](../Calculations/Plane/SpiderTest.md) shows that its order divides both two and three. Thus it is the identity. A reflection calculation translates that identity into the tenth-power spider relation for the Y drawn above.

This gives a route from the two-color rule to the spider. Proving that the group is the Bimonster, including ruling out collapse, still uses the classical identification theorems. The [checks](../Calculations/Plane/README.md) separate the calculations on the plane from the comparison with existing Bimonster software.

[How many positions can a marked ring have?](../Calculations/Plane/FrameTransport.md) · [What a twelve-cycle forces on six nodes](../Calculations/Plane/Hexagon.md) · [Reproduce the checks](../Calculations/Plane/README.md)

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
