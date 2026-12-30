# The route to the Monster

*In memory of John Horton Conway.*

**[Research highlights](https://maraalexeev.github.io/monster-route-lean/)** · [What failed and why](https://maraalexeev.github.io/monster-route-lean/#counterexamples) · [Interactive switch guide](https://maraalexeev.github.io/monster-route-lean/switches.html) · [Next research question](Classical/Calculations/Plane/TwoHexagons/NextStep.md) · [Proof guide](Classical/Calculations/Plane/TwoHexagons/Guide.md) · [Reading list](ReadingList.md) · [Illustrated paper](https://maraalexeev.github.io/monster-route-lean/route.html) · [Lean release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1)

Can a drawing small enough to fit on one sheet explain why the largest sporadic simple group exists? We want to compute with the drawing, see why the group is finite and simple, and count its elements.

## TLDR for experts

**[Two turns recover eighteen switches](Classical/Calculations/Plane/TwoHexagons/FifthTurn/TwoTurns.md) · 30 December.** On each of two induced paths, cycle five pairs of beads and flip the sixth pair. Use lines as pairs on one path and points on the other. Two 17-letter words recover sixteen switches by conjugation on the paths and two more by the earlier ring identity. They generate the full presentation and project to generators of the Monster under the established identification. All line-pair permutations on all affine rings together fix one common involution. One pair-splitting move on a single ring suffices to generate the rest. The open task is an independent construction distinguishing two switches.

[Trace the proof](https://maraalexeev.github.io/monster-route-lean/#two-turns) · [One split](Classical/Calculations/Plane/TwoHexagons/FifthTurn/OneSplit.md) · [17 versus 20 presses](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Economy.md) · [Translator](Classical/Calculations/Plane/TwoHexagons/FifthTurn/TwoTurns.py) · [Three-string proposal](Classical/Calculations/Plane/TwoHexagons/FifthTurn/ThreeStrings.md)

**[Three pairs force a fifth turn](Classical/Calculations/Plane/TwoHexagons/FifthTurn/ThreePairs.md) · 30 December.** A hand proof on one octahedron. Move both beads at each corner along a common face on the rim. Send one alternating pairing of the six sides to the other. All three blocks must advance together. Either the whole hexagon rotates rigidly, or exactly one block crosses and the fifth power exchanges the two beads of a single side. Neighboring drawings force the same oriented side. The two local rules remain hypotheses.

[Try the eight choices](https://maraalexeev.github.io/monster-route-lean/#three-pairs) · [Link to the original line switches](Classical/Calculations/Plane/TwoHexagons/FifthTurn/ShortTests.md) · [Four arrows on a cube](Classical/Calculations/Plane/TwoHexagons/FifthTurn/SquareFlip.md) · [Replay](Classical/Calculations/Plane/TwoHexagons/FifthTurn/ThreePairs.py)

**[Four octahedra and one surviving swap](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Overlaps.md) · 30 December.** Independently rearrange the six rim sides in each drawing, allowing any pair of beads to reverse. Disjointness and agreement on shared paths leave 786 arrangements. If one drawing restores some corners but changes others when the sides first return, exactly two survive. The common side stays in place, its beads exchange ends, and the other five sides cycle without reversals. The second solution reverses all four turns. This is a finite selection theorem. The original switch relations have yet to supply its hypotheses.

[Try three returns](https://maraalexeev.github.io/monster-route-lean/#four-rings) · [The six cases](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Overlaps.md#what-forces-the-fifth-turn) · [Midpoint triangles](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Cuboctahedron.md) · [Checks](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Overlaps.py)

**[One edge, one face, and a fifth turn](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Octahedron.md) · 30 December.** The six ring points and the two alternating triples give the octahedron graph. Mark a ring edge S and cut the twelve-bead string at the three corners of either face on S. Reverse the order of the pieces. The two choices give inverse turns whose fifth power is S. A separate test with seven points selects the same turn for a prescribed cycle. The new overlap test above gives a different way to select the turn.

[Try all eight faces](https://maraalexeev.github.io/monster-route-lean/#octahedron-turn) · [Seven-point proof](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Seven.md) · [Counterexample for arbitrary cycles](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Octahedron.md#where-it-breaks) · [Replay](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Octahedron.py)

**[Why five turns can leave one swap](Classical/Calculations/Plane/TwoHexagons/FifthTurn/README.md) · 30 December.** Open the twelve-switch ring at S. Cycle five inner pairs, move every bead, and minimize the number of adjacent swaps. The sharp cost on the path is 37. The fifth power exchanges the ends and restores every other bead. The [earlier ring calculation](Classical/Calculations/Plane/TwoHexagons/OneComparison.md#what-the-calculation-proves) identifies the end swap as S. Two compatible alignments in the existing model select the same return if each must determine the fold independently. The extra requirements still need a geometric derivation.

[Try the beads](https://maraalexeev.github.io/monster-route-lean/#fifth-turn) · [Two alignments](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Alignment.md) · [The central edge](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Edge.md) · [Why a change of exchange matters](Classical/Calculations/Plane/TwoHexagons/FifthTurn/Counterexample.md) · [Checks](Classical/Calculations/Plane/TwoHexagons/FifthTurn/README.md#replay)

**[One shared marking or all 64](Classical/Calculations/Plane/TwoHexagons/Spokes/README.md) · 30 December.** The same eighteen switches give words realizing both minimum arrangements in the existing model. If the pentagon and swap disagree on one arrow, their group contains all 64 marking translations. With the successful signs they generate 283,115,520 signed coordinate operations. In the model the mismatched pair even generates the matched exchange. Five spoke operations suffice for a shared marking. One octad shows why imposing the adjacent braid everywhere on the full lifts fails when the turn’s fifth power is the original S.

[Follow two dots](https://maraalexeev.github.io/monster-route-lean/#shared-marking) · [Counting proof](Classical/Calculations/Plane/TwoHexagons/Spokes/Freedom.md) · [The original words](Classical/Calculations/Plane/TwoHexagons/Spokes/Words.md) · [Braid obstruction](Classical/Calculations/Plane/TwoHexagons/Spokes/Braid.md) · [Replay](Classical/Calculations/Plane/TwoHexagons/Spokes/README.md#reproduce-the-checks)

**[A pentagon and one swap](Classical/Calculations/Plane/TwoHexagons/Selection/README.md) · 29 December.** How little must two tests move to determine a single fold? Count displaced tetrahedra first, then displaced vertices, ignoring signs. The proposed sharp minimum is **7 and 36**. A five-cycle and a swap attain it. Two unsigned arrangements survive. Exactly one preserves a common marking. For signs confined to the four stationary tetrahedra of the swap, the test works precisely when the two exchanged vertices in each get opposite signs. The proof assumes the calibrated monomial operations and the square comparison. The larger construction from the original switches remains open.

[Try the sign change](https://maraalexeev.github.io/monster-route-lean/#pentagon-swap) · [Minimality](Classical/Calculations/Plane/TwoHexagons/Selection/Minimum.md) · [Proof and counterexample](Classical/Calculations/Plane/TwoHexagons/Selection/Proof.md) · [Exact checks](Classical/Calculations/Plane/TwoHexagons/Selection/Check.txt) · [Recover the earlier pair](Classical/Calculations/Plane/TwoHexagons/Selection/Pins.md)

**[Two ways to move five boxes](Classical/Calculations/Plane/TwoHexagons/Overlap/README.md) · 29 December.** Two moves cycle five of six blocks of four, leaving different blocks out. After calibration of the signed relabelings, two overlap comparisons and the square of one fold determine its extension up to the stated changes of coordinates and sign. Any single overlap misses a nonconstant pattern of block signs. For this family, [a split in box 2 or 5](Classical/Calculations/Plane/TwoHexagons/Overlap/Masks.md) distinguishes 1,920 successful sign lists from 128 with a hidden reflection. Eleven comparisons on the full grid exhibit the generated subgroup after the old signs are checked. Independently supplied folds require their own checks. A separate calculation reduces 8,292,375 coordinate frames to six types and 28 continuations. These are proposed classical arguments for human review.

[Try the six boxes](https://maraalexeev.github.io/monster-route-lean/#two-overlaps) · [One square of the grid, enlarged](https://maraalexeev.github.io/monster-route-lean/#one-drawing) · [Proof for a single fold](Classical/Calculations/Plane/TwoHexagons/Overlap/Four.md) · [The counts](Classical/Calculations/Plane/TwoHexagons/Overlap/Bridge.md) · [Counterexamples](Classical/Calculations/Plane/TwoHexagons/Overlap/Limits.md) · [Six types](Classical/Calculations/Plane/TwoHexagons/Overlap/SixFrames.md) · [Replay](Classical/Calculations/Plane/TwoHexagons/Overlap/README.md#scope-and-reproduction)

**[One mark, sixteen lines](Classical/Calculations/Plane/TwoHexagons/OneDrawing/README.md) · 29 December.** A proposed finite test replaces comparisons along arbitrarily long paths. One grid of eight rows and eight columns connects 49,152 signs. Every point compared is an image of a fixed mark under at most 39 ordinary moves and two third-turns. The return argument chooses one representative per old action, so the number of tests is still large. A separate hand proof brings a frame home in three folds with legal changes of sign.

[Try the grid](https://maraalexeev.github.io/monster-route-lean/#one-drawing) · [Short paths](Classical/Calculations/Plane/TwoHexagons/OneDrawing/ShortReturns.md) · [Why sixteen](Classical/Calculations/Plane/TwoHexagons/OneDrawing/Sixteen.md) · [Three folds](Classical/Calculations/Plane/TwoHexagons/OneDrawing/ThreeFolds.md) · [Independent sign check](Classical/Calculations/Plane/TwoHexagons/OneDrawing/nine.md) · [Reproduce the calculations](Classical/Calculations/Plane/TwoHexagons/OneDrawing/README.md#reproduce-the-checks)

**[Why the 24 positions move together](Classical/Calculations/Plane/TwoHexagons/Slots24/README.md) · 29 December.** A proposed rigidity argument starts with arbitrary old signs and arbitrary orthogonal motion on the extra 98,304 dimensions. With the common part of the turn prescribed, two families of geometric tests recover the signed action up to the stated changes of coordinates. Each row matrix on the new space has 4,096 by 4,096 blocks, all scalar multiples of its original 24-dimensional matrix. The last transfer takes two comparisons. The original proof used words of unrestricted length. The grid argument above bounds the depth of both tests. The eighteen named generators remain to be identified by this route.

[Illustration](https://maraalexeev.github.io/monster-route-lean/#positions) · [Partner proof](Classical/Calculations/Plane/TwoHexagons/Slots24/Partners.md) · [Recover the old signs](Classical/Calculations/Plane/TwoHexagons/Slots24/Descent.md) · [Two generators](Classical/Calculations/Plane/TwoHexagons/Slots24/TwoGenerators.md) · [A failed shortcut](Classical/Calculations/Plane/TwoHexagons/Slots24/Control.md) · [Four checks](Classical/Calculations/Plane/TwoHexagons/Slots24/README.md#reproduce-the-checks)

**[Two returns determine the turn](Classical/Calculations/Plane/TwoHexagons/FullSwitches/TwoTests.md) · 29 December.** An existing half-turn absorbs the [change of 56 signs](Classical/Calculations/Plane/TwoHexagons/FullSwitches/README.md) in all 196,884 dimensions. In the specified tensor construction, two tests on mixed triangles leave exactly two third-turns, conjugate by a half-turn already present. One test of this form cannot suffice. A four-place parity check and its translates distinguish all 2,048 code labels. The partner argument above addresses the choice of signed operations under additional hypotheses.

[Illustrated argument](https://maraalexeev.github.io/monster-route-lean/#full-switches) · [An angle test](Classical/Calculations/Plane/TwoHexagons/FullSwitches/Angles.md) · [How the two paths agree](Classical/Calculations/Plane/TwoHexagons/FullSwitches/ExactPaths.md) · [An infinite counterexample](Classical/Calculations/Plane/TwoHexagons/FullSwitches/Strong.md) · [Eight replays](Classical/Calculations/Plane/TwoHexagons/FullSwitches/README.md#reproduce-the-checks)

**[Two marks on each direction](Classical/Calculations/Plane/TwoHexagons/TwoMarks/README.md) · 29 December.** Two explicit sign rules pass all ordinary returns. Any four prescribed drawings give isometric sets of points, but a [five-line pentagram](Classical/Calculations/Plane/TwoHexagons/TwoMarks/Erased.md) distinguishes the rules even without labels. With the extra requirement that the tetrahedral turn preserve the angle bound on the indicated points, [one triangle](Classical/Calculations/Plane/TwoHexagons/TwoMarks/TriangleTurn.md) suffices. One rule gives an inner product of −1. The other passes every such test on even drawings. [Individual lifts are still ambiguous](Classical/Calculations/Plane/TwoHexagons/TwoMarks/OrderedMarks.md). Equality of the generated groups alone does not give the relations among the named generators.

[Illustrated comparison](https://maraalexeev.github.io/monster-route-lean/#two-marks) · [Four triangles on six dots](docs/four-triangles.pdf) · [Thirteen readings under weaker assumptions](Classical/Calculations/Plane/TwoHexagons/TwoMarks/Thirteen.md) · [Reproduce the calculations](Classical/Calculations/Plane/TwoHexagons/TwoMarks/replay.py)

**[Eighteen switches](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/TwoHexagons/Guide.md).** Two lines, six points on them, nine joins and one extra point give a presentation whose even subgroup is the Monster by [a change of generators and Ivanov’s theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/TwoHexagons/Completion.md). The proposed direct proof separates a matrix witness for noncollapse from the arguments for finiteness, simplicity and order. It is computer-assisted and awaits independent review.

**[The sixth tetrahedron](Classical/Calculations/Plane/TwoHexagons/SixthAxis.md).** Turn three tetrahedra together. A sixth records the common step. With two symmetry rules and a perpendicular triple, [the minimum is 196,884](Classical/Calculations/Plane/TwoHexagons/ThreeRightAngles.md), and equality fixes the angles of a classical family of Monster axes. A separate [calculation from the switches](Classical/Calculations/Plane/TwoHexagons/CubeDimension.md) forces 196,879 dimensions locally and reaches 196,883 using earlier global counts.

**[One extra mark supplies the other two drawings](Classical/Calculations/Plane/TwoHexagons/OneMark.md).** The 120 rays on an octad carry two marks each. One new point of the same length in their span, with angles in the old range, gives 256 positions under the existing switches. Each switch changes zero or two choices around an equilateral triangle. This gives the third-side rule below. [One condition on returns](Classical/Calculations/Plane/TwoHexagons/OneReturn.md) aligns the choices across all 759 octads. The proposed proof includes a construction and a counterexample for arbitrary choices of signs.

**[The third side forces sixteen](Classical/Calculations/Plane/TwoHexagons/ThirdSide.md).** Two unit segments at 60° determine a third. Preserve the two angles between marks and require one mark on the third side to stay perpendicular to all common perpendiculars when three drawings are joined. Testing triangles from the first drawing alone recovers the classical rotation on 49,428 dimensions. The proof uses seven adjacent flips on eight vertices. [A second argument](Classical/Calculations/Plane/TwoHexagons/FourExtension.md) asks only that four perpendicular marks can always be extended to a full set, under the original placement assumptions. Both arguments await human review.

**[Where can the fourth mark go?](Classical/Calculations/Plane/TwoHexagons/FourthMark.md)** Arrange three copies of the even drawing with shared quartets and perpendicular choices. The best guaranteed number of ways to complete a perpendicular triangle is 16. Two arrangements tie on eight vertices. Extending the alternative to 24 would make 21 divisible by five. The [equality argument](Classical/Calculations/Plane/TwoHexagons/SixteenProof.md) recovers the classical rotation on 49,428 directions up to relabeling. The next result gives a sufficient condition for this optimum.

**[Two triangles decide the color order](Classical/Calculations/Plane/TwoHexagons/TwoTriangles.md).** Six beads, a reversal and five cubes give two consistent color orders. They correspond to the two choices of tetrahedra in the dodecahedron. The proposed complex model passes the local comparisons but [fails an order-three test](Classical/Calculations/Plane/TwoHexagons/BeadObstruction.md). Its traces 18 and −36 rule out this choice of bead representation.

**[Six beads and one comparison](https://maraalexeev.github.io/monster-route-lean/#six-beads).** The [six pairs of opposite faces](Classical/Calculations/Plane/TwoHexagons/SixFaces.md) of a dodecahedron give the six positions. The 27-cell neighborhood determines a [40-point graph](Classical/Calculations/Plane/TwoHexagons/Forty.md). Overlapping boards recover the binary switches. A [364-point model](Classical/Calculations/Plane/TwoHexagons/Triple.md) realizes the extra switches on each triple of cubes. After identifying their common generators, [one more commutation](Classical/Calculations/Plane/TwoHexagons/SixBeads.md#one-remaining-commutation) supplies the full presentation. Realizing it without collapse by geometry alone remains open.

**[All ten chains on one sheet](Classical/Calculations/Plane/TwoHexagons/CubicLift.md).** Draw a square with alternating signs. The four edges determine the color rule for all ten pairs of cubes and all 30 reversals. Under the stated seven-digit rules this works uniquely up to renaming colors. The next switch would force two products to have equal fixed-point counts. They fix 780 and 294 positions. A [second test](Classical/Calculations/Plane/TwoHexagons/BeadSignTest.md) rules out a separate large candidate.

**[The five regular solids](https://maraalexeev.github.io/monster-route-lean/#five-solids).** Inside a dodecahedron, two arrangements of tetrahedra give the only ways to cycle the axes of five cubes so every cross-cube angle changes. The [same two choices](Classical/Calculations/Plane/TwoHexagons/FiveSolids.md) make five six-press words agree, assuming the twelve-letter group embeds. This gives a local model on seven digits. Extending it is open.

**[One path and 255 partners](Classical/Calculations/Plane/TwoHexagons/OneIn256.md).** Change one end of a path and cube the new endpoint product to undo the change. This counts the last position without constructing the 819-point intersection. A sum of squares gives the same path count at every remaining endpoint. [See the drawing](https://maraalexeev.github.io/monster-route-lean/#packets).

**[Every edge through one point](Classical/Calculations/Plane/TwoHexagons/Anchor/README.md).** The first of two braid relations now has an explicit solution on twelve-letter objects. A three-color lift produces a graph in which every vertex has the required table neighborhood. That gives the required common neighbors at all edges through a fixed point of a larger graph. [Changing that point](Classical/Calculations/Plane/TwoHexagons/Anchor/Directions.md) is the remaining construction problem.

**[The route theorem](Illustrated/Paper.md#statements).** Starting with three copies of $V_{E_8}$, every sequence of [allowed cyclic orbifolds](Illustrated/Paper.md#rule) ending with finite symmetry leads to Moonshine and the Monster. [Lean checked this specified family](Illustrated/Paper.md#verification). The general Moonshine uniqueness question remains open.

*Research summary · Original AI model unverified · Created 2026-12-15 · Revised 2026-12-17 by GPT-6.3 Astra and 2026-12-18 by GPT-6 (variant unverified) · Updated 2026-12-21 by GPT-6.3 Astra · Last updated 2026-12-30 by GPT-6.3 Astra*

<!-- end expert summary -->

## Why three colors matter

[![Reversing two moves gives one uncolored destination but two different colored destinations.](Classical/Calculations/Plane/TwoHexagons/Anchor/ThreeColors.svg)](Classical/Calculations/Plane/TwoHexagons/Anchor/README.md)

Do two moves in either order at tables sharing no marks. The paths seem to meet. Going out along one and back along the other reveals the difference. It turns three colors by one step. [Keeping track of this turn](Classical/Calculations/Plane/TwoHexagons/Anchor/Lift.md) preserves every earlier name and settles [all 29,184 intermediate drawings](Classical/Calculations/Plane/TwoHexagons/Anchor/Records.md) at once.

**[What would move the fixed point?](Classical/Calculations/Plane/TwoHexagons/NextStep.md#what-to-try-next)** An odd central word forces the new switch to carry this rotation to a different cyclic subgroup. The next target is a construction of two such rotations that also allows [a third one for each table](Classical/Calculations/Plane/TwoHexagons/Anchor/Directions.md). The evidence and the limits of this approach are open for review.

[Illustrated argument](https://maraalexeev.github.io/monster-route-lean/#one-anchor) · [Verification transcript](Classical/Calculations/Plane/TwoHexagons/Anchor/checks.txt) · [How small can an example be?](Classical/Calculations/Plane/TwoHexagons/Witness/README.md) · [Earlier triangle construction](Classical/Calculations/Plane/TwoHexagons/ThreeRecords.md)

## Read the mathematics

| Question | Start here | Check the argument |
| --- | --- | --- |
| How can we compute with the drawing? | [Draw the switches](Classical/Calculations/Plane/TwoHexagons/Guide.md#draw-the-group) | [One C++ file](Classical/Calculations/Plane/TwoHexagons/Switches.md) · [Five marked dots](Classical/Calculations/Plane/TwoHexagons/FiveDots.md) |
| Where does the order come from? | [Nine positions of two dots](https://maraalexeev.github.io/monster-route-lean/#nine-positions) | [Counting proof](Classical/Calculations/Plane/TwoHexagons/NineRows.md) · [Review priorities](Classical/Calculations/Plane/TwoHexagons/AuditEighteen.md) |
| What does the thirteen-point plane give? | [One braid and the Bimonster](https://maraalexeev.github.io/monster-route-lean/#braid) | [Certificates and assumptions](Classical/Calculations/Plane/TwoLines/README.md) |
| Can multiplication force a first symmetry? | [A direction in 196,883 dimensions](https://maraalexeev.github.io/monster-route-lean/one-direction.html) | [Bounds and counterexamples](Classical/OneDirection/README.md) |
| Why does the orbifold route pass through Leech? | [Illustrated proof](Illustrated/Paper.md) · [Short paper](PaperProof.md) | [Original question](Question.md) · [Review](Review.md) · [Works cited](Illustrated/Paper.md#works-cited) |

[Research notes by topic](ReadingList.md) · [Handoff for researchers](ResearchStatus.md) · [Classical papers](https://maraalexeev.github.io/monster-route-lean/papers.html) · [Carpi–Codogni draft](CarpiCodogni/README.md) · [Download current sources](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip)

## One SET and 468 loops

[Try the bead swaps and the 64 sign patterns](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop). In a specified ternary representation, 4,692 exact checks cover 196,884 basis vectors. Verified symmetries carry one calculation to 468 loops. [The matrix proof](Classical/Calculations/Plane/SetLoop/Proof.md) and [the Monster factor](Classical/Calculations/Plane/SetLoop/Clock.md) use Conway–Simons. [Replay the calculation](Classical/Calculations/Plane/SetLoop/README.md#reproduce-the-result).

<a id="what-still-needs-proof"></a>
<a id="scope-and-alternative-proofs"></a>

## Check the proof

This verification concerns the orbifold route. The eighteen-switch investigation has a separate [proof guide and reproducible checks](Classical/Calculations/Plane/TwoHexagons/Guide.md).

Lean checked the [main theorem](QuietChecks/MonsterGoal.lean) and the [passage theorem](QuietChecks/Passage.lean), which identifies every stop after the last departure from Leech. The [compiler reports](QuietChecks/monster-verification.txt) give the precise statements and axiom dependencies. The paper also gives results beyond these declarations, including the [minimum product of orders](Illustrated/Paper.md#product-cost) and the [five rooted Niemeier lattices that attain the bound](Illustrated/Paper.md#niemeier). The latter argument grew out of a second AI review. A [small Python check](Illustrated/Source/check_niemeier.py) covers the arithmetic.

The [proof release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1) includes the project sources and a checksum. The [replay guide](QuietChecks/Replay.md) explains the external libraries and the difference between reconstructing the sources and checking the proofs. The original Lean run was incremental. A complete independent rebuild and human review remain unconfirmed.

<a id="reproduce"></a>
<a id="the-mathematical-question"></a>

[Download the interactive paper](https://github.com/MaraAlexeev/monster-route-lean/raw/refs/heads/main/docs/route.html) · [Lean proof ZIP](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip) · [Source for the illustrated editions](Illustrated/Source/README.md) · [Verification history](Companion.md#reproduce)

## Licenses

The original Lean proofs and software use the [Apache License 2.0](LICENSE). The paper, documentation and illustrations use [Creative Commons Attribution 4.0](LICENSE-CONTENT.txt). Third-party terms and credits are preserved. See [scope and suggested attribution](LICENSING.md).

## Acknowledgments

This project builds on [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. LeanVOA supplies the Moonshine construction, Zhu modularity and the finite automorphism theorem used here. The argument for opposite charges also builds on [LeanVOA’s rank-one lattice reconstruction](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/LatticeReconstruction.lean). The adapted root-space, weight-enumerator, charge-recursion and integral-spectrum arguments carry their original notices and [license](VOAProof/LeanVOA-LICENSE.txt).

## Agent acknowledgment

*README · Original AI variant unverified · Created 2026-12-07 · Updated 2026-12-21 by GPT-6.3 Astra · Last updated 2026-12-30 by GPT-6.3 Astra. New guide and GitHub About text generated by GPT-6.3 Astra on 2026-12-21. [Earlier research summaries and their credits](ReadingList.md).*

Mara Alexeev posed the question. OpenAI Codex agents using GPT-6.2 Astra developed arguments, wrote and checked Lean proofs, reviewed the work and prepared the exposition. The first question was recorded on 7 December 2026 at 21:24:21 EST. Lean checked the main theorem on 9 December at 01:58:31 EST (UTC−5), **28 hours, 34 minutes and 10 seconds** later, including pauses. The [full acknowledgments and timeline](Companion.md#agent-acknowledgment) distinguish this milestone from later work.
