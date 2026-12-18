# Two moves from thirteen points

*Classical proof proposals for review · AI-generated · Original model unverified · Created 2026-12-15 · Rewritten and illustrated by GPT-6.3 Astra · Last updated 2026-12-17*

Can a drawing small enough to make with a crayon explain why the Monster exists? A good drawing would let us compute with the group and see why it is finite and simple. It might even tell us how to count its elements.

<a id="main-findings"></a>

## Start with four marks

Number thirteen points around a circle. Mark **0, 1, 3 and 9**. Call the four marks a line. Rotating them gives thirteen lines.

![The six pairs of marks give the six possible circular distances, each exactly once.](figures/six-gaps.svg)

The six pairs of marks have six different gaps. So any pair of points determines exactly one line. The same argument with the shifts reversed shows that any two lines meet in exactly one point. This is the projective plane of order three.

The drawing has two uses. With a marked point and line, it supplies coordinates for [two matrices you can try](#1-try-the-two-moves). Within that representation, **one edge of a cube decides a sign at every point**. With switches at all 26 points and lines, a different argument gives [a relation for the Bimonster](#antipode), two copies of the Monster together with a symmetry exchanging them.

[One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [The decisive edge](#one-edge) · [One SET and 468 loops](#set-loop) · [What remains open](#proposed-research-plan)

<a id="3-what-the-plane-supplies"></a>

## From thirteen points to 24 positions

Call the original line $D$. Set aside point 0 and line $D$. That leaves twelve points and twelve lines. Think of the three other points on $D$ as directions at infinity. The nine points off $D$ form a three-by-three affine plane.

Each remaining point selects eight of the 24 positions.

* An affine point selects itself, the three directions and its four lines.
* A direction selects the other two directions and the six remaining lines through itself or point 0.

Any two selections overlap in four places. Combine selections by cancelling repetitions. The twelve independent choices give 4,096 subsets, the **extended binary Golay code**. Of these, 759 have size eight and 2,576 have size twelve. The remaining subsets are the 759 complements of the eight-element sets, the empty set and the full set.

<a id="4-why-the-rotation-needs-three-matrices"></a>

**The first move, $U$, rotates the marks.** Rotation moves the very point and line we set aside. To keep track of it, encode the choices as twelve bits. A bit can be flipped, or its value can set a sign. Flip first and the sign reverses. This simple rule lets us track the rotation on three spaces at once.

| Space | Dimension |
|---|---:|
| Symmetric matrices on the 24 positions | 300 |
| One symbol for each pair of opposite shortest Leech lattice vectors | 98,280 |
| A copy of the 24 positions at every bit string | 98,304 |
| **Total** | **196,884** |

<a id="5-what-the-second-move-adds"></a>

**The second move, $X$, connects the spaces.** For two positions let $A$ be the symmetric matrix with ones at the two corresponding off-diagonal entries. Let $B,C$ be the short symbols for the difference and sum of the two coordinate vectors, up to scale. One of the cycles is

$$
A\ \longmapsto\ B+C\ \longmapsto\ B-C\ \longmapsto\ A .
$$

Other cycles connect short symbols to the third space. A signed Fourier transform on each of the 759 eight-element sets completes the rule. These choices use [Norton’s generators and the constructions of Conway and Seysen](../Calculations/Plane/FromFlag.md). How much of the second move do we actually have to specify?

<a id="one-edge"></a>

## One edge decides the signs

Give each point and line a switch that squares to the identity. A point switch and a line switch **braid** when the point lies on the line, meaning their product cubed is the identity. All other distinct switches commute. In the matrix calculation we only need products of an even number of switches.

<a id="6-why-the-signs-matter"></a>

To calculate a **star** at a point, choose a line through it and omit the point. Multiply the line switch by the three remaining point switches in a fixed order and cube the result. There are four ways to do this at each point.

<a id="calculated-sign"></a>

**Proposed theorem.** Keep the [specified ternary space, bit operations and rotation](../Calculations/Plane/PairTheorem.md). Suppose an invertible second move satisfies the point and line equations and commutes with the three prescribed sign changes at infinity. Then all 52 star calculations give their prescribed values. In particular, if $p=P_aP_b$ is a pair of point switches and $d_a,d_b$ are stars calculated at its ends, then

$$
d_a p d_a=d_b p d_b.
$$

Here is the decisive part of the proof. Take two lines

$$
D=\{0,1,3,9\},\qquad H=\{11,12,1,7\}.
$$

They meet at 1. Omit 1 from $H$ to form the star $e$. Its three remaining points miss $D$, and $H$ misses 0 and 9. So $e$ commutes with both $x=P_0D$ and $p_9=P_0P_9$. It must commute with their combination $m=x p_9 x^{-1}$.

**A move commuting with a star must preserve its sign.** If $e$ fixes a vector, it fixes its image under $m$ as well. In symbols, $(vm)e=(ve)m=vm$.

<a id="sign-count"></a>

### Why the sign could have gone wrong

Arrange the nine points off $D$ in three rows, one for each line through 0 other than $D$. A local count of subsets, up to taking complements, settles all but 22 cases. Each exception fits in one row. We can count them at sight. There is one empty set and each row has seven nonempty subsets, giving $1+3\cdot7=22$.

A line across the rows toggles one point in each row. Each of the two rows outside the chosen one now contains one marked point. Even after taking the complement, both rows are mixed. The new pattern cannot be exceptional. The [two-line argument](../Calculations/Plane/BadCubes.md) shows that a genuine exception would have to remain exceptional under this change.

![Toggling the three points of a transversal creates two mixed rows, which stay mixed under complementation.](figures/affine-rows.svg)

The product of a pair operation with its conjugate measures the change made by the star. On the third space we want this change to negate every vector. A [count of simultaneous signs](../Calculations/Plane/OppositeCube.md) leaves two possibilities. In each 24-dimensional space of fixed point readings, the change fixes either **zero** or **eight** independent directions. The same number occurs throughout.

Suppose it fixes eight. Each of the three directions at infinity gives a bit we can flip. The eight combinations are the corners of a cube. For each of 24 simultaneous eigenvectors, mark every corner with a plus or a minus. At any corner we can read four signs, one there and one at each neighbor. The eight fixed directions must each give an even number of minus signs on every face.

Four signs determine just one pattern with even parity on every face. Fill in the missing corner on each of the three faces touching the starting corner. Any opposite face then gives the last sign. The other sixteen directions have an odd total number of minus signs. For an odd pattern we may fill in three of the four unseen signs freely. Parity decides the last. That leaves at most nine candidates for any reading.

Here is how to rule candidates out. At each corner we use, the [24 positions](../Calculations/Plane/ThreeCubes.md) tell us how often a reading is available. Set aside one copy of the candidate. If it has odd parity, there must still be room for eight even patterns. Applying that test to three readings forces one edge and the signs on two faces.

![The move sends corner 1 to corner 5. The two corresponding faces for the other line have zero and one minus signs.](figures/three-cubes.svg)

* **Read from $D$.** The move $m$ takes the one-dimensional space $A$ at corner 1 onto $B$ at corner 5.
* **Read from $H$.** The same two spaces now lie in different cubes. Multiply the four signs on each displayed face to get the sign of $e$. At $A$ all four are positive. At $B$ exactly one is negative.

The star would fix a nonzero vector at $A$ and negate its image at $B$. That contradicts commutation. **Eight is impossible.**

Zero fixed directions gives the required sign on the third space. On the other two, [three simultaneous discrepancies](../Calculations/Plane/SharedEven.md) would exclude more dimensions than they could replace. A [second line through the omitted point](../Calculations/Plane/LastLeaf.md) eliminates the remaining individual errors. The complete argument uses finite computations and still needs human review.

[Proof in five steps](../Calculations/Plane/PairTheorem.md) · [Check the three cubes](../Calculations/Plane/corner_counts.py) · [Why incidence alone fails](../Calculations/Plane/Obstruction.md)

<a id="7-what-two-commuting-lines-determine"></a>

## How much of the second move is forced?

The prescribed stars determine which three spaces the second move cycles through. Add the assumption that it preserves the form. There are 2,048 sets of 24 short symbols, and at first each could use a different orthogonal basis. Commuting line switches give a single equation to compare those choices.

For $x=P_0L_0$, $p=P_0P_{-j}$ and $y=P_{-j}L_j$, cancel the repeated point switches to get

$$
 x^{-1}p y=L_0L_j=L_jL_0=y^{-1}p x .
$$

Writing this equality in two rotated bases makes one overlap constrain many others. The [common basis argument](../Calculations/Plane/CycleFreedom.md) and [rotation calculation](../Calculations/Plane/Gauge.md) recover **49,152 cycles** up to a simultaneous change of coordinates. For the [rest of the matrix](../Calculations/Plane/LineRigidity.md) we also fix the 24 diagonal units. [An example allowing the diagonal to move](../Calculations/Plane/PairGram.md#why-the-diagonal-assumption-matters) explains why that qualification matters.

<a id="1-try-the-two-moves"></a>

## Try the two moves

Both matrices are invertible over a finite field, so the group they generate is finite. Start with one nonzero coordinate and apply the letters from left to right. How many repetitions bring the vector back?

[Calculate in the browser](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane)

The first returns for $U$ and $X$ are 13 and 3. For $UX$ the first return is 70. A return period divides the order of the group. [Eleven short words](../Calculations/Plane/witnesses.py) exhibit all fifteen primes on [Ogg’s list](TwoMoves.md). The calculation leaves the connection with supersingular elliptic curves unexplained.

<a id="2-where-conway-s-y-appears"></a>

## Conway’s Y and the Bimonster

Start again with the switches alone. Their 26-node incidence diagram contains Conway’s $Y_{555}$. Each arm has five steps. Counting the center on each arm gives the other name, $M_{666}$.

![Conway’s Y inside the incidence diagram. Adding the missing nodes closes the rings.](figures/plane-y.svg)

The incidence relations alone give an infinite group. On the Y, [Ivanov and Norton](https://web.ma.utexas.edu/users/allcock/research/monstrous.pdf#page=4) add the spider relation. On the plane, [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494) require chordless twelve-cycles to act like successive swaps of twelve letters. [Soicher](https://webspace.maths.qmul.ac.uk/l.h.soicher/simonandthemonster.pdf#page=25) gives a relation on a single triangle. These presentations give the Bimonster. Can a drawing explain the extra relation?

<a id="antipode"></a>

### Twelve paths, one opposite point

The three vertices and three sides of a triangle alternate around a hexagon. Cut it at any switch. The five remaining switches act as adjacent swaps of six counters. Keep all six cuts, each with its own label. The [resulting graph](../Calculations/Plane/Antipode.md) has a simple description. Write down six integers. A step changes one entry by one. The sum modulo six labels the cut. Adding one everywhere leaves the position unchanged.

Ask for the smallest drawing preserving the labels, translations, permutations of the counters, all twelve neighbors and the distinction between going straight and turning. This minimum is an additional geometric assumption.

![A turn has two possible middle points. A straight path has one. Twelve straight paths of length three meet at the same opposite point.](figures/antipode.svg)

A turn can be taken in either order. A straight two-step path has only one middle point. Let $m$ be the order of transferring one unit between entries. Order two would identify the ends of all doubled steps, so $m$ must exceed two.

At finite order each cut begins with $m^5$ sum-zero records modulo $m$. If a record vanishes, swap two entries and subtract. Their difference must vanish modulo $m$, so only constant records can disappear. There are at most $\gcd(m,6)$ of those. The minimum is attained at $m=3$, giving $3^5/3=81$ positions per cut and **486 in all**.

At this minimum keep the parity of the sum and the six residues modulo three up to a common shift. These data distinguish all $2\cdot3^5=486$ positions. The twelve neighbors remain distinct, and a doubled step has only one middle point because two distinct one-step changes cannot add to the same doubled change modulo three and a common shift. Three straight steps restore every residue and reverse the parity. All twelve paths therefore end at the same point.

<a id="one-triangle"></a>

What does that say about the switches? Three increases in place 2 and three decreases in place 4 end together. Subtract one everywhere from the difference of the two records to obtain $(-1,2,-1,2,-1,-1)$. So this displacement acts trivially.

Label the switches $a,b,c,d,e,x$ around the hexagon. The [word calculation](../Calculations/Plane/TriangleDimension.md#the-fourth-power-and-the-converse) shows that $(axcbed)^4$ leaves the order of the counters unchanged and translates by the negative of that very displacement. Thus $(axcbed)^4=1$. The identification of the resulting group uses the classical presentation theorem.

<a id="set-loop"></a>

## One SET and 468 loops

**What can six cards tell us about a matrix with 393,768 rows?** Put the 26 switches on two copies of our 196,884-dimensional space. Each switch trades the copies. We want to know whether the switches around a loop act like swaps on a necklace.

Number nine cards in reading order. Color goes by row and number goes by column. In this square any two cards determine a third. For each attribute the three must be all alike or all different.

Take away **1, 5 and 9**. All three are solid, and their colors, counts and shapes are all different. Two cards survive in every row and column. Join each surviving pair. Go straight through the crossing at 5.

![Cards 1, 5 and 9 leave a single loop through 2, 3, 6, 4, 7 and 8. Read each joining line as a switch too.](figures/set-loop.svg)

Count the joining lines as switches too. Read C1 as the first color row and N3 as the third number column.

**2** — C1 — **3** — N3 — **6** — C2 — **4** — N1 — **7** — C3 — **8** — N2 — **2**

### What must card 2 do?

Cut the loop at card 2. Place the remaining eleven labels in the gaps between twelve beads. A label swaps the two beads beside it. Walk from C1 to N2, then back from 8 to C1. On the outward walk A travels all the way to the right. On the return, B travels all the way to the left. Every middle bead goes home.

![The eleven gaps between twelve beads and the end swap required of card 2.](figures/set-beads.svg)

On the open path the [checked switch relations](../Calculations/Plane/SetLoop/Proof.md#verify-the-pair-rules-first) let us use the rules for adjacent swaps. So the 21-step walk exchanges the ends. **Does the actual matrix of card 2 equal that walk?** If it does, applying card 2 and then walking the path gives the identity. Call this 22-switch test $D$. Proving $D=I$ is what it means to *deflate* this loop.

### Why two mistakes cannot hide each other

The five card switches **3, 6, 4, 7, 8** swap only interior beads. They commute with the end swap and with card 2. Add the two directions for **shape** ($s$) and **fill** ($f$). They miss every row and column. So we have seven switches that commute with $D$ before we know whether $D$ passes.

Fix $f$ red. Pair each of the other dots with $f$. Two switches bring us back to the same copy. These six pairs commute with one another. Each pair splits vectors into a red part that it fixes and a blue part that it negates. If a pair is called $Q$, then

$$
v=r+b,\qquad vQ=r-b.
$$

Add the answers to isolate red. Subtract to isolate blue. Modulo three, doubling just changes the sign. Repeat for all six pairs and we can recover every one of the **64 color patterns** separately.

![Seven dots with fill fixed red. Three blue dots and four red dots give twelve unlike pairs, drawn as solid lines.](figures/set-seven.svg)

There is even a way to count the basis vectors in each pile with two crayons. All red gives 4,692. When both colors occur, start with 4,416 and subtract 128 for each unlike pair. Three blue dots and four red ones give $3\times4=12$ unlike pairs, leaving 2,880 vectors. The [signed counts](../Calculations/Plane/SetLoop/Proof.md#why-the-pile-sizes-fit-on-a-drawing) explain the numbers.

**Take one unused basis vector from each pile and add them.** If $D$ fixes the sum, it fixes each of those vectors, since we can separate the colors again and $D$ respects them. Continue until the largest pile runs out. The computer checked all 4,692 sums exactly. The crayons explain why this checks every vector.

| Color split | Piles | Vectors per pile | Vectors covered |
|---|---:|---:|---:|
| 7 and 0 | 1 | 4,692 | 4,692 |
| 6 and 1 | 7 | 3,648 | 25,536 |
| 5 and 2 | 21 | 3,136 | 65,856 |
| 4 and 3 | 35 | 2,880 | 100,800 |
| **Total** | **64** | | **196,884** |

### From one loop to the Monster

The fill switch exchanges the two copies and commutes with the entire loop. That gives the other 196,884 coordinates. A [fold, a relabeling and a rotation](../Calculations/Plane/SetLoop/TheFold.md) carry the loop to all 468 chordless twelve-cycles. Each of these changes has been checked on the matrices themselves. A picture of the symmetry alone would leave that step unproved.

With all 325 pair relations and all 468 deflations, the [Conway–Simons theorem](https://doi.org/10.1006/jabr.2000.8494) and a kernel argument identify the doubled action with the **Bimonster**. On one copy the even words give a single Monster. The [clock argument](../Calculations/Plane/SetLoop/Clock.md) shows that the original two moves $U$ and $X$ generate that factor.

This is a computer-assisted proof for the specified matrices, open to independent review. SET supplies the geometry. The choice of signed bit operations and triality still needs an explanation from geometry alone.

[Full matrix proof](../Calculations/Plane/SetLoop/Proof.md) · [Run the calculation](../Calculations/Plane/SetLoop/README.md#reproduce-the-result) · [Verification log](../Calculations/Plane/SetLoop/verification.txt)

*SET section, diagrams and interactive figures · AI-generated by GPT-6.3 Astra · Created 2026-12-17 · Last updated 2026-12-17*

<a id="9-which-group-did-we-construct"></a>

## Identifying and counting the group

Return to the two matrices. A [signed change of coordinates](../Calculations/Plane/Comparison.md#2-does-one-change-of-basis-work-for-both-moves) matches both generators with Norton’s pair on every basis vector. That identification uses the established Monster representation and group theory.

<a id="8-how-much-of-simplicity-follows"></a>

**A short argument for simplicity, conditional on a centralizer calculation.** Let $z$ negate just the third space. A [normal generation argument](../Calculations/Plane/Normal.md) handles any normal subgroup containing $z$. For a normal subgroup intersecting the signed bit group trivially, the [centralizer argument](../Calculations/Plane/Centralizer3.md) would imply that conjugation by $z$ fixes only the identity. It then acts by inversion. Indeed the elements $g^{-1}g^z$ are all distinct, hence fill this finite subgroup, and conjugating each by $z$ gives its inverse. The two conjugates of $z$ by $X$ and $X^2$ also act by inversion, yet their product is $z$. Two inversions cancel. The subgroup must be trivial. This covers both cases because every noncentral element of the bit group has commutator $z$ with some other bit operation.

**Why the order calculation uses two fields.** In one step of the count, an inner product gives 57,407 candidates modulo three and just 63 modulo 127. Following actual pairs reaches all 63. The [paired calculation](../Calculations/Plane/OrderAudit.md) recovers the known order using local group facts and the reference implementation. Deriving those inputs from the drawing would give a more independent explanation.

<a id="proposed-research-plan"></a>

## What remains to explain

1. <a id="which-parts-of-the-second-matrix-must-we-prescribe"></a>**The starting signs.** Can an incidence rule supply the three initial commutations in the prescribed representation? In a [different representation](../Calculations/Plane/Obstruction.md) every pair fails.
2. <a id="can-neighboring-triangles-force-the-same-opposite-point"></a>**The minimum.** Can neighboring triangles force one opposite point without a size assumption? A [near-counterexample](../Calculations/Plane/TwoLeaves.md) omits just one point.
3. <a id="can-the-same-two-matrices-give-simplicity-and-the-order"></a>**The centralizer.** Can we identify every operation commuting with $z$ directly from the matrices? This would address the main dependency in the simplicity argument.

<a id="cube"></a><a id="one-pair"></a><a id="five-switches"></a><a id="two-frames"></a><a id="from-frames-to-spider"></a><a id="three-tests"></a>

[Five switches and the cube](../Calculations/Plane/FurtherReading.md#five-switches) · [Two paths and the spider](../Calculations/Plane/FurtherReading.md#two-paths) · [Alternative sign tests](../Calculations/Plane/FurtherReading.md#sign-tests)

[Further arguments and counterexamples](../Calculations/Plane/FurtherReading.md) · [All calculations](../Calculations/Plane/README.md) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html)

*The rotating line, affine rows and cube diagrams were generated by GPT-6.3 Astra on 2026-12-16. The Y and opposite-point illustrations come from the 2026-12-15 edition, with original model unverified.*
