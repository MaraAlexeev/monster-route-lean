# Two moves from thirteen points

*Classical research proposals · 16 December 2026 · AI-generated, for independent review*

Can we describe the Monster on one page and calculate with that description? In the spirit of John Conway, we also want the drawing to explain why the group is finite and simple, and how to compute its order.

Draw thirteen dots in a circle, numbered 0 to 12. Mark 0, 1, 3 and 9. Rotate the marks one step at a time. Each pair of dots appears together exactly once. Call each set of four a line. This is the projective plane over the field of three elements.

[Main findings](#main-findings) · [Proposed research plan](#proposed-research-plan) · [Try the moves](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html)

## Main findings

**One triangle explains a relation.** The three vertices and three sides give six switches. Draw their possible moves, preserving the six labels, the symmetries and the distinction between going straight and turning. The [smallest such drawing](#antipode) has 486 vertices. From any vertex, all twelve ways of walking straight for three steps reach the same opposite point. That coincidence gives the extra relation in Soicher’s presentation of the **Bimonster**, two copies of the Monster together with a symmetry that exchanges them. The identification of the full presentation uses a classical theorem. Minimizing the drawing is our extra assumption.

**One edge forces agreement at every pair of points.** A star is an involution calculated from a line by omitting one point. In the proposed proof, all four calculations at each of the thirteen points give the prescribed star. The key is [a move that must preserve a sign](#one-edge). We keep the ternary coordinates, the rotation, the point and line equations and three local commutations. The earlier pair comparison and the three tests on row operations now follow. With an isometry and a fixed diagonal, this supplies the sign used to [recover 49,152 cycles](#7-what-two-commuting-lines-determine) up to a common change of basis.

**Two inner products recover a symmetry.** Keep a short axis and every axis whose inner product with it is 0 or 1 modulo 127. Their span determines an involution. The [paired calculation](#9-which-group-did-we-construct) uses this observation to recover the known Monster order under stated local assumptions. It also exposes a failure of counting directly modulo three.

The first argument concerns the **Bimonster**. The last two concern matrices in **one Monster** and use additional structure. [Eleven short words](#1-try-the-two-moves) exhibit all fifteen prime divisors. What could make the extra structure inevitable?

## Proposed research plan

### 1. Can neighboring triangles force the same opposite point?

**First priority.** Try to replace the minimum by a weaker rule. Keep the distinction between turns and straight paths, and ask each straight walk to return after six steps. On one triangle, either all six directions share a halfway point or each has its own. [Both cases occur](../Calculations/Plane/Antipode.md#two-ways-to-get-the-wrong-answer).

Use four points with no three collinear. Start with two triangles sharing a side, then add the last joining line. **Can six different halfway points survive when neighboring triangles share switches?**

![Two triangles share A, AC and C. Adding BD completes four triangles on the same four labeled points.](figures/quadrangle.svg)

Each labeled point and each joining line carries a switch. The crossing of the diagonals adds no switch. Around each triangle, alternate vertices and sides to form a hexagon. Label its switches $a,b,c,d,e,x$ in order. Add the [return relation](#one-triangle) $(abcdex)^5=1$ to the [incidence rules](#2-where-conway-s-y-appears).

**Result so far.** Erase $D$ but leave all three new lines $AD,BD,CD$. [An explicit example](../Calculations/Plane/TwoLeaves.md) still has six distinct halfway points. The switch at $D$ would have to commute with the entire first triangle and braid with the added lines. In these particular matrices only the identity commutes with the triangle. The example therefore stops one point short. It leaves the two-triangle question open.

**Next test.** Work with $D$ present, initially without $BD$. Derive $(axcbed)^4=1$ or find a model where it survives. A counterexample on both triangles would make $BD$ the next test. Failure to extend one representation settles neither question.

### 2. Which parts of the second matrix must we prescribe?

**Result so far.** The [two-line proof](#one-edge) derives the pair comparison and the product relation in the fixed ternary model. The decisive step tests three lists of at most 256 sign assignments each. Several larger checks enter elsewhere.

**Next test.** Can we see the decisive edge in the plane before listing the signs? Start with $L_8=\{1,5,6,8\}$ and the outside point 2. The line through 2 and 6 meets $D$ at 9. These data describe [both ends of the edge](../Calculations/Plane/OneEdge.md#2-the-edge-and-its-two-signs). Seek a direct incidence count for the two signs. The [reflection example](../Calculations/Plane/Obstruction.md) shows that any such explanation has to use some feature of the chosen representation.

### 3. Can the same two matrices give simplicity and the order?

**Result so far.** The [centralizer audit](../Calculations/Plane/OrderAudit.md) found that even after 46 entries disappear modulo three, the other 506 still identify the frame. All 502 transitions in the counting argument worked simultaneously modulo three and modulo 127. The proof uses local group facts and the reference matrix implementation.

**Next test.** Verify the local relations directly from the flag formulas. In particular, when a symmetry of the frame exchanges the two directions of the order-three move, check that the same correcting operation works in both fields. This would remove a dependence on the reference action.

[Read the geometric test](#antipode) · [Inspect the matrix construction](#3-what-the-plane-supplies) · [Questions for independent readers](Review.md)

<a id="2-where-conway-s-y-appears"></a>

## The plane, the Y and the Bimonster

Place a switch at each point and each line. The diagram has 26 nodes and 52 edges. Each switch is an involution. Two switches commute unless joined by an edge, in which case their product has order three. We say that such a pair **braids**.

These Coxeter relations give an infinite group. Which additional relation should we impose?

Conway’s $Y_{555}$ appears inside the diagram. Each arm has five steps. Counting the center on each arm gives the name $M_{666}$. Circles are points and squares are lines. The highlighted path will also give a word in the matrix calculation.

![The three arms of Conway’s Y with the path from P0 through L0 and P1 to L12 highlighted.](figures/plane-y.svg)

Three classical answers describe the same group.

* **On the Y**, [Ivanov and Norton](https://web.ma.utexas.edu/users/allcock/research/monstrous.pdf#page=4) use the spider relation. With center $a$ and first two switches $b_i,c_i$ on each arm, it is $(ab_1c_1ab_2c_2ab_3c_3)^{10}=1$.
* **On the plane**, [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494) require every chordless twelve-cycle to act like the successive swaps on a circle of twelve letters. This is called *deflation*.
* **On one triangle in the plane**, [Soicher](https://webspace.maths.qmul.ac.uk/l.h.soicher/simonandthemonster.pdf#page=25) imposes a fourth power. We will derive the word from a drawing.

In each presentation the universal group is the Bimonster, $(\mathbb M\times\mathbb M)\rtimes C_2$. Its even words form the product of the two Monster groups. Projecting to one factor lets us interpret the product of a point and a line as a move in one Monster. A particular representation satisfying the relations could have a kernel.

<a id="antipode"></a>

## Why the straight paths meet

Draw three noncollinear points $A,B,C$ and their sides. In the incidence diagram they form a hexagon. Cut it at $AC$. The remaining path

$$
A,\quad AB,\quad B,\quad BC,\quad C
$$

acts as the five adjacent swaps of six counters. An extra point on $AC$ commutes with all five switches but braids with $AC$. This prevents the closing switch from being just another ordinary swap.

![The upper triangle and its extra point. Below, the same side closes three triangles drawn on a twelve-cycle.](figures/three-triangles.svg)

Repeat the cut at each of the six nodes. For a given cut, regard two words as the same position if they differ by a preliminary permutation along the remaining path. This gives six lists of positions, one per cut. Draw the hexagon joining the six starting positions, then draw all its images under the triangle switches.

The [coset calculation](../Calculations/Plane/Antipode.md#why-there-are-six-directions) gives a simpler description. Write six integers. One step adds or subtracts one in a single place. Adding one everywhere leaves the position unchanged. The sum modulo six specifies the cut. We retain all six marks and twelve incident edges, and require that translations and permutations preserve any identifications we make.

> Make the smallest drawing in which you can tell going straight from turning a corner.

After one step, changing coordinates gives two ways to reach the same endpoint. You can take the steps in either order. Require exactly one continuation, apart from retracing, that belongs to no such square.

![A turn gives a second way around a square. In the minimum drawing the twelve straight paths of length three from P meet at Q.](figures/antipode.svg)

**Why 486?** Moving one unit from one place to another is called a transfer. Let $m$ be the order of a transfer. At $m=2$ every doubled step in a given orientation has the same endpoint. Going straight is indistinguishable from turning. For $m>2$ repeating the step is the unique straight continuation.

At finite order there are $m^5$ sum-zero records modulo $m$. If a record disappears, exchange two entries and subtract. The resulting transfer must also disappear. Hence the entries all agree modulo $m$. Only constant shifts are possible, and at most $\gcd(m,6)$ of them preserve the sum. Thus each list has at least $m^5/\gcd(m,6)$ positions. Infinite order gives an infinite list.

At three we can attain 81 positions per cut. At four the bound is 512, and it is larger still at every higher order. The unique minimum has **six lists of 81 vertices**. Its entire record is the parity of the sum and the six entries modulo three up to a common shift. A [six-dimensional reflection construction](../Calculations/Plane/Antipode.md#realization-with-the-seventh-switch) realizes the seven switches directly.

**Why one opposite point?** Three steps in a straight line restore all six residues and reverse the parity. This works in either direction on every axis. The endpoint is independent of the first step.

<a id="one-triangle"></a>

### The fourth power

Label the five path switches $a,b,c,d,e$ and the closing switch $x$. Three increases in place 2 reach the same point as three decreases in place 4. Subtract the two records and then subtract one everywhere. The difference is $(-1,2,-1,2,-1,-1)$. Its negative is exactly the displacement of

$$
(axcbed)^4 .
$$

The [word calculation](../Calculations/Plane/TriangleDimension.md#the-fourth-power-and-the-converse) gives zero permutation part. The word is therefore the identity in the triangle group. [Soicher’s propagation theorem](https://www.academia.edu/171380475/Some_computations_in_the_Monster_group_and_related_topics) takes this relation from one triangle to all of them. We can also reach it by asking for a [faithful affine action in four dimensions](../Calculations/Plane/TriangleDimension.md).

**Where the choice enters.** The plane pairs each vertex with its opposite side. That specifies which *type* of cut lies opposite, leaving open which copy of that cut to use. The common endpoint follows from our choice of minimum. An [order-six example](../Calculations/Plane/Antipode.md#two-ways-to-get-the-wrong-answer) has a closed hexagon in each direction but six different halfway points. In the full ternary example all forward paths meet, and the backward ones meet somewhere else.

**Why the fifth power in the plan?** With words acting from left to right, $abcde$ cycles the six counters. Following it by $x$ leaves one place fixed by the permutation and cycles the other five. Repeating five times adds five in the fixed place and subtracts one everywhere else. Thus the [six-step return](#proposed-research-plan) along axis $i$ kills $6e_i-\mathbf1$, where $e_i$ is a coordinate unit. Subtract two such relations to see that $m$ divides six. The straight rule leaves just $m=3$ or $6$. At three the return also kills the common shift. At six the fourth power is a nontrivial involution, because its displacement reduces to three times a transfer. This gives a specific word to test in a larger diagram.

<a id="cube"></a>

## What the cube can detect

Now follow a different object. Take the switch $P$ of an extra point on $AC$. A position is the image of $P$ under conjugation by triangle moves. Draw the edge from $P$ to $P^x=x^{-1}Px$ and every image of that edge under the triangle group. In this drawing, a step is a **transfer** between two counters. In the six lists above a step changed just one counter.

Write $g=abcde$. The closing switch and its two images $x^{g^2},x^{g^4}$ use three disjoint pairs of counters. They commute. Applying every subset gives the eight corners of a cube. Applying all three reaches $Q$.

![Three steps lead from P to Q. A two-step shortcut through R is drawn in gold.](figures/cube-shortcut.svg)

The three green steps give $(1,-1,1,-1,1,-1)$. A two-step route gives $(0,1,0,1,0,-2)$. Their difference is exactly the displacement of the fourth power. The common antipode therefore supplies the shortcut.

<a id="five-switches"></a>

### Five switches and the converse

Call a position *detected* if its switch braids with at least one of the five path switches. The starting position commutes with all five.

The [cube proof](../Calculations/Plane/Cube.md) shows that **one shortcut across this particular cube forces detection of every changed position**. Two steps leave at least two counters untouched. Comparing with the three-step record forces a nonzero common shift. The only possible order is three. Every changed position then has unequal entries in two adjacent places, and the swap there detects it. An arbitrary cube can give a [false positive](../Calculations/Plane/Cube.md#why-the-cube-must-come-from-the-switches).

Here the word may fix $P$ and still act elsewhere. Starting with the cube alone requires [an additional argument at eleven neighboring switches](../Calculations/Plane/AcrossTriangles.md) in our proof of the full relation. Starting with the six lists avoids that step. [Original five-switch proposal (PDF)](https://maraalexeev.github.io/monster-route-lean/five-switches.pdf)

<a id="one-pair"></a>

### Other tests on the 81 positions

There are three useful ways to recognize the same local geometry.

* **[Complete triples](../Calculations/Plane/CloseTriples.md).** Make a list of the images of all seven switches under the triangle. Whenever two positions $u,v$ braid, require that $uvu=vuv$ already occur on the list. The binary example lacks just one switch.
* **[Interchange sides and diagonals](../Calculations/Plane/Redraw.md).** Two steps on disjoint pairs form a square. Ask if the graph joining ordinary neighbors is isomorphic to the one joining opposite corners of such squares. A map sending steps to diagonals in just one direction can fail.
* **[Count common neighbors](../Calculations/Plane/OnePair.md).** One nonadjacent pair with at least seven common neighbors suffices. Six can fail. Once the test passes, every nonadjacent pair has twelve common neighbors.

![Common neighbors of zero and (1,1,−1,−1,0,0) in the two ternary models.](figures/one-pair.svg)

For the last test start at zero. Add one at the row number and subtract one at the column number. Dots show which results also neighbor $(1,1,-1,-1,0,0)$. Identifying common shifts cycles the three pairs of entries, giving eight additional dots. The resulting 81 points and their six-point lines form the [van Lint–Schrijver geometry](https://ir.cwi.nl/pub/9913/9913D.pdf#page=7).

<a id="two-frames"></a>

## How two paths give the same exchange

Return to the plane. In the lower half of the [triangle drawing](#antipode), one line closes three paths to form three triangles. If the fourth power holds on all three, the [three-triangle calculation](../Calculations/Plane/TriangleCertificate.md) proves deflation of the surrounding twelve-cycle directly. Here is the geometric content.

Choose four points $A,B,C,D$ with no three collinear. The lines $AC$ and $BD$ meet at $O$. Each has a fourth point, respectively $C'$ and $B'$. Compare the routes $A,B,C,D$ and $A,B',C',D$.

![The paths have the same endpoints. A circle is a point and a square is the line joining consecutive points.](figures/two-frames.svg)

Each route uses seven switches. Both include the switches at $A$ and $D$, which commute. So they share at least four operations. The [two-path proof](../Calculations/Plane/TwoFrames.md) shows that one more shared operation forces **exactly 24**. In particular either path can build the very same exchange of the two end switches by conjugation.

There is a shorter test with different counts. Assign $A$ exclusively to the upper route and $D$ exclusively to the lower. The resulting disjoint strings of six switches each act as adjacent swaps on seven counters. An operation common to both strings commutes with the four inner swaps of the first, which permute its five middle counters. The only nonidentity possibility is the swap of the two ends. Thus the disjoint strings share **one or two** operations. Two is equivalent to deflation.

This condition on one ring does not generally propagate. [One example](../Calculations/Plane/TwoFrames.md#6-two-counterexamples) passes on exactly one ring and another fails on all 468.

<a id="from-frames-to-spider"></a>

### From the rings to the spider

Under deflation, close each pair of arms of the Y to a twelve-cycle. The new switch is already a word in the old ones. [Two rounds](../Calculations/Plane/YDiagram.md) recover all ten missing switches.

The [ring reflection argument](../Calculations/Plane/RingReflection.md) realizes the half-turn of an affine plane by a word in switches. Three successive half-turns about the vertices of a triangle give another half-turn. Repeating them fixes the labels, but a central group element could remain. The [three-arm calculation](../Calculations/Plane/SpiderTest.md) shows its order divides both two and three. This removes the ambiguity and gives the spider relation. The presentation theorem and the [local calculations](../Calculations/Plane/README.md) play separate roles.

<a id="1-try-the-two-moves"></a>

## Try the two matrices

We now use the thirteen points in a second way. Choose the incident pair $P_0,L_0$. From this marked plane and the [one-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) we construct two matrices over the field of three elements. The first, $U$, rotates the plane. The second, $X$, cycles three families of vectors at the marked pair. In the established Monster representation, $X$ corresponds to the projection of $P_0L_0$ onto one factor of the even subgroup.

The calculator uses all 196,884 coordinates. It generates the matrices from the four marked indices and the given rules. Start with a single nonzero coordinate. How many repetitions of $UX$ bring that vector back?

[Calculate in the browser](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane)

The first returns for $U$ and $X$ are 13 and 3. Together they give 70. The last preset gives 59. A period divides the order of the element, which divides the order of the group. [Eleven words](../Calculations/Plane/witnesses.py) exhibit all fifteen primes on [Ogg’s list](TwoMoves.md). This proves divisibility. It leaves the exponents and the connection with supersingular elliptic curves to explain.

**Finiteness is immediate.** Both matrices are invertible over a finite field. The [implementation](../Calculations/Plane/fromflag.py) does not load Monster elements. Identifying the finite group is a separate step.

<a id="3-what-the-plane-supplies"></a>

## What the plane supplies

Write $P_r\in L_s$ when $r+s\in\{0,1,3,9\}$ modulo 13. Set aside $P_0,L_0$. Call the three other points on $L_0$ the points at infinity. For each remaining point select eight positions.

* At a point at infinity take the other two points at infinity and the six remaining lines through this point or $P_0$.
* At any other point take that point, all three points at infinity and the four lines through the point.

Two selections intersect in exactly four places. Add selections by cancelling repeated entries. Their binary sums form the extended binary Golay code. The twelve independent selections give 4,096 different subsets. Their sizes are remarkably restricted.

| Size | 0 | 8 | 12 | 16 | 24 |
|---|---:|---:|---:|---:|---:|
| Number | 1 | 759 | 2,576 | 759 | 1 |

Each subset has two descriptions. It is a choice of twelve bits telling us which selections to add, and a pattern of signs on 24 positions. The two descriptions give very different ways to act on it.

<a id="4-why-the-rotation-needs-three-matrices"></a>

### Why the rotation needs three matrices

The rotation moves the point and line we set aside. We cannot implement it by permuting just the remaining 24 positions. Instead record pairs of points and the configurations of lines through points by operations on the twelve bits. A bit can be flipped, or its value can determine a sign. The order of those two operations changes the sign. That is the essential extra information in the [table of point and star operations](../Calculations/Plane/FromFlag.md).

Rotate those operations by one step. The same rotation determines all of the following.

* It permutes a distinguished list of 98,280 operations up to sign. Keep the signs to get a signed permutation $L$.
* Each operation in the list labels a line through the origin in 24 dimensions. For the 24 chosen independent lines, the chosen vectors have pairwise inner products of 16. This fixes their relative signs and determines the orthogonal matrix $R$ up to an overall sign. Check it on every line.
* The rotation acts on the space with one basis vector per bit string. To calculate its matrix $S$, first find the image of the all-zero string by adding 64 signed basis vectors and dividing by eight. Flipping the bits then gives all the other rows.

In the last two cases the condition that thirteen steps give the identity fixes the sign. Use $R$ on symmetric matrices, $L$ on the short lines and $S$ and $R$ together on the tensor product. This gives

$$
 U=\operatorname{Sym}^2 R\;\oplus\;L\;\oplus\;(S\otimes R),
 \qquad 300+98\,280+4\,096\cdot24=196\,884.
$$

<a id="5-what-the-second-move-adds"></a>

### What the second move adds

The first move preserves each of the three spaces. The second sends vectors from one space into another. For example, for two coordinate positions $i,j$ let $A_{ij}$ be the symmetric matrix with its two off-diagonal entries there equal to one. Write $B_{ij}$ and $C_{ij}$ for the symbols of the lines through $u_i-u_j$ and $u_i+u_j$. The rule is

$$
 A_{ij}\longmapsto B_{ij}+C_{ij}
 \longmapsto B_{ij}-C_{ij}\longmapsto A_{ij}.
$$

Another family of cycles connects short lines to the tensor product. On each eight-element selection the same 64 by 64 signed Fourier matrix completes the definition. Its cube is the identity by an elementary sum over subsets. The [derivation](../Calculations/Plane/FromFlag.md) checks both the orientations and the sum.

**Why a Fourier matrix?** A bit flip gives a sign in one description and adds a subset in another. If the second move converts one operation into the other, then moving across a row of its matrix changes an entry by a prescribed sign. Once you know the first entry, you know the entire row. The rule for a point off the chosen line fixes the relative signs between rows. The cube fixes the last sign.

The [precise argument](../Calculations/Plane/Forced.md) assumes the cycles connecting the singleton lines to the tensor and requires the conjugated bit flips to act consistently on all three spaces. It derives the full action on the remaining 49,428 dimensions with one orientation convention. If we drop the sign requirement, changing the sign on a single symbol gives a counterexample.

<a id="6-why-the-signs-matter"></a>

### Why the signs matter

Reversing $X$ passes all thirteen local order tests for the point-line diagram. But there are two ways to compute the sign attached to a point. Calculate it from the four points on a line, or calculate it at another point and rotate. For the reversed move, the answers differ at point zero. [The signed test](../Calculations/Plane/Signs.md) detects the error. Replacing a generator by its inverse leaves the generated group unchanged, so a group order check could never settle this convention.

A second choice matters for the proposed research. Put $p_i=P_0P_i$ in the chosen factor and $v=\prod_{i=1}^{12}p_i$. The other projection gives $vX^{-1}v$. The product of the thirteen stars, computed from the point and line words, is the identity for $X$ and a nontrivial sign for the other projection. This [factor test](../Calculations/Plane/Signs.md#two-ways-to-change-the-sign) distinguishes the two.

The code and the point operations can be motivated by incidence. The choice of short lines and the rule for $X$ use substantial ideas of [Norton](https://qmro.qmul.ac.uk/xmlui/bitstream/handle/123456789/8484/Farooq_A_PhD_final.pdf), Conway and [Seysen](https://arxiv.org/pdf/2002.10921#page=20). Under explicit locality and symmetry hypotheses a [restricted search](../Calculations/Plane/shears.py) recovers the bit table up to conjugacy. It takes the short lines and the second move as given. We have no proof that bare incidence forces these choices.

<a id="7-what-two-commuting-lines-determine"></a>

## What the commuting lines determine

Imagine erasing the entire second matrix $x$. Keep the bit operations, the rotation and the 24 fixed diagonal units. We want an isometry of order three satisfying the point relations, the three commutations with the given stars at infinity and the twelve equations for commuting lines. Put $z=+1$ on the symmetric and short symbols and $z=-1$ on the tensor space. Write $Q$ for the given group of signed bit operations on these spaces.

**Our earlier sufficient condition** was
$$
 x^{-1}zx\in Q .
$$
This says that changing coordinates by $x$ takes one particular sign change to some bit operation. We do not specify which one. Under these hypotheses the whole matrix is determined up to a change of basis preserving the given bit operations and the rotation.

The crucial equation has a short geometric origin. Write $x=P_0L_0$, $p=P_0P_{-j}$ and $y=P_{-j}L_j$. Cancelling repeated point symbols gives
$$
 x^{-1}p y=L_0L_j=L_jL_0=y^{-1}p x.
$$

**1. Which sign change?** With membership in $Q$ assumed, counting dimensions cuts the possibilities down to two. The wrong one would make two 24-dimensional matrices have the same trace. Their traces are $8$ and $-8$, different even modulo three. This [one-line comparison](../Calculations/Plane/FrameTest.md) forces the bit translation by the all-ones word. It determines which three families the second move cycles through.

**2. Which coordinates?** There are 2,048 sets of 24 singleton symbols. Initially each set could use a different orthogonal basis. Express the equation for two lines in two rotated bases. A nonzero overlap lets us compare signs in the two descriptions. Each comparison then applies to a whole rectangle of 32 rows and 32 columns. After three passes through the 768 rectangles the [calculation](../Calculations/Plane/CycleFreedom.md) leaves just one common basis. A [second check](../Calculations/Plane/cycle_independent.py) finds the same overlaps using binary characters.

**3. Is that basis compatible with the rotation?** Each nontrivial power of the rotation contains a solid square of 16 rows and 16 columns. Symmetry of the product of two lines determines its entries up to row and column signs. Two squares share twelve row positions. There are four ways their signs could agree on the overlap. Testing against the other powers leaves exactly one. The [rotation proof](../Calculations/Plane/Gauge.md) recovers all 576 entries.

![Two powers of the actual coordinate rotation modulo three. Their dense squares share twelve row positions.](figures/rotation-squares.svg)

Rows and columns are reordered separately in each picture to align the shared rows. [Generate this diagram](../Calculations/Plane/rotation_picture.py).

**4. What is left?** The remaining singleton signs must agree along each orbit of the rotation. Changing signs once on whole orbits removes them. This recovers the 49,152 cycles. The [earlier two-line argument](../Calculations/Plane/LineRigidity.md) now recovers the pair cycles and all 759 Fourier matrices. Each step is a proposal for independent review.

**Why the qualification about coordinates?** In the earlier problem, with both the singleton and pair cycles fixed in their original orientation, exactly 64 matrices pass the tests. There is a simple description of their differences. The 13 lines make 78 unordered pairs. Under rotation, the pairs fall into six classes according to their separation on the circle. Each class gives thirteen coordinate symbols whose signs can all be changed together. These changes commute with the first move. Every word relation survives, and all 64 descriptions give the same group up to conjugacy.

[How the 78 coordinates arise](../Calculations/Plane/OrbitSigns.md) · [The reconstructed pair cycles](../Calculations/Plane/PairGram.md) · [Checks and counterexamples](../Calculations/Plane/README.md)

This is a computer-assisted argument for review. The [diagonal counterexample](../Calculations/Plane/PairGram.md#why-the-diagonal-assumption-matters) explains why the plan keeps that hypothesis. Dropping it and allowing the pair images throughout the symmetric block permits an inequivalent representation satisfying every word identity. Below we give [a second route to the sign condition](#calculated-sign) using a local comparison equivalent to the product imposed to choose a factor.

<a id="sign-count"></a>

### How much of the sign test follows from the equations?

Start again without assuming $x^{-1}zx\in Q$. What can the point equations alone tell us, given the three local star commutations?

The three signs $z$, $x^{-1}zx$ and $xzx^{-1}$ commute. That lets us count their eight possible patterns. The space fixed by the first two has dimension **49,428**. This is exactly the combined size of the symmetric, pair and octad spaces in the known construction. Equality of dimensions still leaves a question about which vectors they contain.

The indices of the 2,048 singleton spaces form 256 cubes. Moving along any edge exchanges two multiplicities, say $a$ and $r$. At an index with no extra symbols, counting the dimensions forces $r\ge 3a$. Find such an index on each parity of the cube and we get $a\ge 3r$ as well. Both multiplicities vanish. This works in 234 cubes and forces the conjugated sign to negate **1,242 entire singleton spaces**.

**What would finish it?** Choose any eight of the nine points off the marked line. Each supplies a coordinate sign change through its row of the code. Suppose these eight operations preserve both common spaces, where the first two signs are both positive or both negative. Then the signs already known on eight singleton spaces determine the sign on all 2,048. On the tensor space we still have at least $2^{24}$ possibilities satisfying the local equations.

Here the commuting lines matter. They force the remaining 24-dimensional involution to commute with all thirteen of its rotations. If the rotation moved one simultaneous eigenspace, it would cycle thirteen different spaces. Adding the thirteen images of a nonzero vector would produce a nonzero fixed vector. But the 24-dimensional rotation has none. Thus the involution commutes with the rotation. The 21 positions distinguished by the eight rows must have a common sign. An invertible three-by-three submatrix of the rotation forces the same sign on the other three positions. The two traces above decide which sign it is.

[Proof and counts](../Calculations/Plane/RowSigns.md) · [An unsuccessful search for a counterexample](../Calculations/Plane/ShortMixing.md)

<a id="three-tests"></a>

### Three tests from one triple

There is a shorter condition. Start with the points $4,7,11$. Multiply their labels by three modulo thirteen, then do it again. This operation preserves the marked line. The three triples are

$$
\{4,7,11\},\quad \{7,8,12\},\quad \{8,10,11\}.
$$

For each triple, perform its three coordinate sign changes together. For this sufficient condition we only ask that each **product** preserve the two common spaces. It imposes no separate test on an individual change.

![Each of the eight columns gives the three coordinates with the indicated sign pattern. Green minus signs mark positions that change sign.](figures/three-tests.svg)

Each operation changes twelve of the 24 signs. So does any product of two or all three. The eight possible sign patterns occur three times each. This gives a reason to look at these particular triples.

**How the proof works.** On the singleton symbols the three products act by adding binary words to the indices. Their eight combinations carry the 1,242 known spaces onto all 2,048. Even the best pair of affine shifts reaches only 2,024 by this argument.

The tensor calculation leaves one 24-dimensional matrix for each of 32 indices. In any two distinct rotated descriptions, every pair of indices occurs together exactly four times. So the line equation compares every matrix with every matrix in the rotated description. The [proposed proof](../Calculations/Plane/ThreeTests.md) shows that all 32 matrices must agree and be scalar.

One numerical obstruction is especially useful. At the last step, each pair among thirteen rotated matrices commutes up to a sign. If even one of those signs were negative, their products would give 4,096 independent matrices. The space of 24 by 24 matrices has dimension just 576.

[Two finite checks of the matrix argument](../Calculations/Plane/ThreeTests.md#8-a-second-check-of-the-lemma-for-the-three-products) · [Repeat the calculations](../Calculations/Plane/three_tests.py)

<a id="calculated-sign"></a>

### Why one pair forces the three symmetries

Use the ternary space, the rotation $U$, the point pairs $p_i$ and the given stars $s_i$ of the [flag construction](../Calculations/Plane/FromFlag.md). Keep the point and line equations and the three commutations $[x,s_i]=1$ for $i=1,3,9$. Those commutations differ from the **three products of row operations** above, which we want to deduce.

There are four ways to calculate a star at a point. Choose a line through the point and omit that point. The other three points and the line form a four-node diagram of type $D_4$. Its central inversion is the calculated star. Start with the star at 1 obtained by omitting 1 from $\{0,1,3,9\}$ and rotate this choice around the circle. Call the resulting stars $d_i$. For example $d_1=(x p_3p_9)^3$.

**The earlier sufficient condition.** Choose any two distinct points $a,b$. Their pair operation is $p=P_aP_b$. Ask the stars at its two ends to give the same conjugate,

$$
d_a p d_a=d_b p d_b .
$$

We do not prescribe that common value. [Norton’s factor relation](../Calculations/Plane/Signs.md), $(d_1U)^{13}=1$, already implies the comparison for an adjacent pair. The new proof also goes in reverse.

**Proposed conclusion.** All four calculations at each point give its prescribed star. The move takes the central sign $z$ to the all-ones translation $w$. Thus all nine individual row operations preserve both common subspaces. The three products follow at once. This step uses no fixed diagonal. For the [full reconstruction](#7-what-two-commuting-lines-determine) we keep the isometry and fixed diagonal hypotheses.

![On the left three certified moves force the fourth edge of a square. On the right the last possible exceptions join zero to 1, 3 and 9.](figures/star-square.svg)

**1. One pair reaches the whole circle.** A star commutes with every pair missing its point. So the change it makes to a pair containing that point is independent of the other endpoint. Equality at two points repeats at every step of size $b-a$. Since thirteen is prime, those steps reach all points. [Twelve short symbols and one eight-vertex cube](../Calculations/Plane/CalculatedSign.md) identify the common change as $z$.

The usual product relation gives the starting equality because a pair of adjacent dots commutes with eleven of the thirteen factors. If all thirteen multiply to one, the pair must commute with the product of the other two. This says exactly that those two stars give the same conjugate.

**2. Three known edges give the fourth.** [Five signed letters](../Calculations/Plane/Lines.md) suffice to compare stars across two lines. On the tensor space, one common character space then makes three calculations at a point agree. A small square finishes the comparison with the given stars. To get from 4 to 5 go via 6 and 7. The steps use stars 2, 1 and 2. Since they commute and square to one, that path acts exactly like star 1. The numbers here label character spaces, distinct from the thirteen points. [One block of 24 symbols](../Calculations/Plane/TensorStars.md) supplies the fourth calculation at the point.

**3. The last exceptions cannot cancel.** On the other summand, any discrepancy requires certain point signs to occur together. When a required partner is absent we can exclude that possibility. Repeating the [two exclusion rules](../Calculations/Plane/EvenStars.md) leaves just three possible exceptional labels at point zero,

$$
\{0,1\},\quad\{0,3\},\quad\{0,9\}.
$$

At point $i$ add $i$ to both entries. No unordered pair occurs on two lists, since none of $1,3,9$ is the negative of another modulo thirteen.

**4. Three losses, one replacement.** Suppose each star is wrong in $r$ independent directions. Rotation makes this number the same at every point. At points 1, 3 and 9 the errors use disjoint triples, all inside the prescribed singleton space $W$. Each error excludes $r$ directions from the negative space of $x^{-1}zx$ on the even summand. Together they leave at least $3r$ dimensions of $W$ outside that negative space. Both spaces have dimension 49,152. At point zero the [line identity](../Calculations/Plane/EvenStars.md#6-three-losses-and-one-replacement) allows at most $r$ dimensions outside. Thus $3r\le r$, forcing $r=0$.

The product of the thirteen calculated stars is now the product of the thirteen given stars, which is one. The one-pair comparison and the full product relation are therefore equivalent under the stated hypotheses. The next argument derives both from the remaining hypotheses.

[Proof guide and verification scripts](../Calculations/Plane/README.md) · [Alternative argument for changes of basis](../Calculations/Plane/MixedProbe.md)

<a id="one-edge"></a>

### Why the comparison follows for every pair

**The idea fits in one drawing.** Suppose a move takes a vector from $A$ to $B$. A symmetry commuting with that move must give the same sign at both ends, whenever it acts by signs there. If it fixes the vector at $A$, it also fixes its image at $B$.

![Lines D and H meet at 1. A move on D would join two coordinates with opposite signs under a star on H.](figures/crossing-sign.svg)

Take the lines $D=\{0,1,3,9\}$ and $H=\{11,12,1,7\}$. They meet at 1. Omit 1 from $H$ to calculate its star $e$. The three remaining points of $H$ are off $D$. And $H$ misses 0 and 9. The incidence rules therefore make $e$ commute with both $x=P_0D$ and $p_9=P_0P_9$. In particular it commutes with the move

$$
m=x p_9 x^{-1}.
$$

**How the edge arises.** In the fixed ternary coordinates, each point character on the tensor space has 24 dimensions. The change a calculated star makes to its point pair is measured by multiplying the conjugated pair by the original pair. We want this change to be $-I$ here. The [count on an eight-vertex cube](../Calculations/Plane/OppositeCube.md) leaves two possibilities. The change fixes zero or eight of the 24 directions. The number is the same in every frame.

Suppose it fixes eight. At each vertex one can read four signs. There are only 256 ways to put a sign at each of eight vertices. To test one assignment, reserve the four-sign reading it uses at each vertex. Count how many of the eight required directions could still fit, including the reserved one if it qualifies. [Three small counts](../Calculations/Plane/OneEdge.md) give a contradiction.

* The first forces $m$ to carry the coordinate line numbered 53,442 to the one numbered 59,568. This is one edge of the cube.
* Read the same two coordinates from $H$. The second count forces $e$ to fix the first line pointwise. The third forces $e$ to negate the second.

For a nonzero $v$ on the first line this gives $(ve)m=vm$ and $(vm)e=-vm$. They differ over the field of three elements. Commutation rules out eight.

**Why this answers the question.** With zero fixed directions the change is $-I$ on the tensor part. The proof still has to show it is $+I$ on the other part. [Three simultaneous discrepancies](../Calculations/Plane/SharedEven.md) would cost more dimensions than they could replace. A [second line through the omitted point](../Calculations/Plane/LastLeaf.md) rules out the last individual discrepancies. This recovers the given star at all 52 flags. For every pair both ends give the same conjugate $zp$.

**Where the construction matters.** A [25-dimensional example](../Calculations/Plane/Obstruction.md) satisfies all the incidence rules and the rotation, yet every pair fails. The result uses the prescribed representation, including the three starting commutations. Explaining the three counts directly from the geometry would bring the proof closer to a one-page construction.

[Exact hypotheses and proof guide](../Calculations/Plane/PairTheorem.md) · [Shortest numerical check](../Calculations/Plane/one_move.py) · [A second count using three exclusions](../Calculations/Plane/RankEight.md)

<a id="8-how-much-of-simplicity-follows"></a>

## How much of simplicity follows?

Write $H=\langle U,X\rangle$. Let $z$ negate the tensor part and fix the other two spaces. A useful calculation with these matrices is that **any normal subgroup containing $z$ is all of $H$**.

Write $p_i$ for the image of $P_0P_i$. The first and last edges of the highlighted path in the [Y diagram](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) give $P_0L_0$ and $P_1L_{12}$. Put $x=X$ and $y=UXU^{-1}$. The four nodes of the path suggest the [five-letter identity](../Calculations/Plane/PointWord.md)

$$
p_1=xyx^{-1}y^{-1}x .
$$

By rotation and the local star operations we get the signed translations and phases forming a group $Q$. Conjugating a bit translation by $X$ gives a [coordinate sign change](../Calculations/Plane/SignLift.md) $Y$. Two lists of conjugates of $z$ span the 24-dimensional binary space $Q/\langle z\rangle$. Thus killing $z$ in a quotient kills $Q$ and $Y$. Now $(UY)^{12}=U^{13}=1$ kills $U$, and $(p_2X)^2=X^3=1$ kills $X$. See the [normal generation calculation](../Calculations/Plane/Normal.md).

Every noncentral element of $Q$ has commutator $z$ with some element of $Q$, by the nondegenerate pairing on the quotient by its center. Thus every normal subgroup meeting $Q$ nontrivially contains $z$ and is all of $H$.

**What if a normal subgroup meets $Q$ only in the identity?** We know a local subgroup $G$ that commutes with $z$. The [proposed centralizer proof](../Calculations/Plane/Centralizer3.md) aims to prove $C_H(z)=G$. It uses external facts about the local action and a computer-assisted calculation with orbits of vectors. This is the step most in need of independent review.

If that equality holds, a normal subgroup meeting $Q$ trivially also meets $G$ trivially by the [local group argument](../Calculations/Plane/Comparison.md#4-an-alternative-route-to-simplicity-for-review). Conjugation by $z$ then fixes only the identity in the subgroup, so it acts by inversion. Its two conjugates by $X$ and $X^2$ do the same. Their product is $z$. Two inversions cancel, so $z$ acts trivially as well. The subgroup must be trivial.

<a id="9-which-group-did-we-construct"></a>

## Identification and order

There are two different ways to check what the construction gives.

**Compare with the known Monster.** One signed change of coordinates matches both $U$ and $X$ with [Norton’s pair](TwoMoves.md). The [comparison](../Calculations/Plane/Comparison.md#2-does-one-change-of-basis-work-for-both-moves) checks every basis vector for each generator, giving 393,768 comparisons of full output vectors. Identifying the resulting group uses the established representation and maximal-subgroup results. It already relies on the simplicity of the Monster.

**Count by fixing two vectors.** Choose one axis, a compatible partner and an operation fixing both. The [earlier calculation](Crayon.md) made this count in an established representation. Our [paired calculation](../Calculations/Plane/OrderAudit.md) joins the two finite fields in the same argument. All 502 moves take paired vectors to their stated destinations. Reversing the moves gives the same orbit sizes row by row, starting with the same 196,560 short axes. This proves a bijection on the axes. Since they span, the two group actions are isomorphic.

Why use two fields? In one row, an inner-product test for orthogonality gives **57,407 candidates modulo three and only 63 modulo 127**. Transporting actual pairs reaches all 63. A concrete false match in the larger list even fails to be fixed by the required involution.

Why does fixing a pair suffice? Keep a short axis $P$ and all axes with inner product 0 or 1 with it modulo 127. In each field their span has dimension 100,628. Give this space sign $+1$ and its orthogonal complement sign $-1$. The calculation recovers the involution at $P$ from just those inner products. For the chosen pair the two involutions multiply to $z$. Every group element fixing the pair must therefore commute with $z$.

The [audit and counts](../Calculations/Plane/OrderAudit.md) give the known order under the local action, comparison and centralizer hypotheses. The paired calculation still uses the reference implementation. An independent derivation from the plane would have to supply those inputs.

The [one-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) give a finite group we can compute with. A comparably short proof of its order and simplicity remains the goal.

[Run the calculations](../Calculations/Plane/README.md) · [Review the arguments](Review.md) · [Return to the findings](#main-findings)
