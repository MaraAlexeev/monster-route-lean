# What the drawing explains and what remains

[Try the square](https://maraalexeev.github.io/monster-route-lean/#four-step) · [Erase a triangle](https://maraalexeev.github.io/monster-route-lean/#triangle-shortcut) · [Try the halfway test](https://maraalexeev.github.io/monster-route-lean/#three-scores) · [Try the mark](https://maraalexeev.github.io/monster-route-lean/#angle-gap) · [The angle proof](FifthTurn/FiniteByDistance.md) · [The diagram](Guide.md#draw-the-group) · [Long proof guide](Guide.md) · [What to check](#the-first-independent-audit)

## Project assessment

**The short version.** The definition fits on a sheet of paper. We can calculate with it. The [angle proof](FifthTurn/FiniteByDistance.md) gives a short geometric explanation for finiteness of the real model. The [halfway test](ThreeScores.md) now connects the model to the abstract presentation. Two further arguments recover the order. Their main ideas fit on a page. Checking their inputs still takes a great deal more. The [triangle argument](TriangleShortcut.md) gives local edits for a return with three uses of the last switch. The [four-step argument](FourStep.md) gives a geometric shortening rule for ordinary paths and a general replacement for two braid steps. We now want a small repertoire of moves on the original switches.

### What the reader can do with a crayon

Draw two rows of three dots. Join each top dot to each bottom dot. Place one more dot on three joins forming a matching, so each original dot occurs once. The seven dots and eleven lines are switches. Each undoes itself. Incident switches satisfy $aba=bab$. Other pairs commute. Press a row line and its three dots, then repeat twice more. Require the two rows to give the same result. Take the even words.

Why choose this drawing? In this particular family, adding the last dot gives the first genuinely new operation after fifteen switches. Of 84 ways to choose three joins, only the six matchings avoid collapse. See [what the eighteenth changes](Eighteenth.md). The number of generators alone has no special status.

### Where the evidence stands

| Question | Current answer | Important dependency |
|---|---|---|
| Which group does this describe? | The proposed [change of generators](Completion.md) takes the even group to the Monster. | This identification uses Ivanov’s classical theorem. |
| Can one compute a move? | The [three-string construction](FifthTurn/FromThreeStrings.md) supplies an explicit rational action and a calculator modulo three. The real action is proposed to be faithful on even words. | Faithfulness here uses the real model. The modular calculator is a separate tool. |
| How much does the drawing force? | The proposed complex minimum is [196,883](Witness/ThreePoints.md). The [24 cards](Witness/OneMotion.md), [return signs](Witness/ReturnSign.md), and [rigidity proof](Witness/Rigidity.md) aim to recover the entire action there. | The comparison is part of the presentation. Uniqueness allows a basis change and a simultaneous sign. The calculations need human review. |
| Why are there finitely many matrix motions? | Distinct positions of special marks have cosine at most $1/3$. Their images span. [The proof](FifthTurn/FiniteByDistance.md) covers all eighteen switches, including the tensor part. | Direct verification of a multiplication in this model, independent of the uniqueness and large graph arguments. The isolation idea goes back to Conway. |
| Can two abstract positions share a mark? | The proposed [three-measurement proof](ThreeScores.md) rules this out. It gives faithfulness on even words and simplicity. | Local separation, the old subgroup, and one pentagon family. |
| How many positions? | [Counting by dimension](LinkOrder.md) and [counting by intersections](FarMoments.md) agree on 97,239,461,142,009,186,000. Multiply by the stabilizer order to obtain the classical group order. | Both use local geometry. The first uses [a card reflection](AxisFusion.md) and a rank bound, the second uses additional path geometry. Neither needs [the final nine-row calculation](NineRows.md). |

The classical arguments here are research proposals. The separate Lean result about routes to Moonshine does not verify these switch proofs.

## One mark and seventeen switches

Complete the two rows to an affine plane. The third parallel row has a switch $h$. A [specific mark](FifthTurn/FiniteByDistance.md#7-one-mark-identifies-a-switch) and the matrix for $h$ determine one another. The first seventeen switches fix the mark. The eighteenth moves it through an angle with cosine $13/256$. These are exact calculations in the real model.

**Result of the proposed shortcut.** A word returns the mark exactly when it equals some word in the first seventeen switches. [The proof](ThreeScores.md) counts abstract positions and real marks separately. Three scores measured in one neighborhood give more than half the upper bound on positions, and every mark occurs equally often. [Removing any one score fails](ThreeScores.md#three-measurements-give-more-than-half) for the same bound, even after changing the shift.

### Can three local measurements replace an orbit count?

Yes for the stabilizer test, subject to the earlier inputs. We computed the scores $-1,8,-4$ by [decomposing the neighboring marks](ThreeScores.md#why-the-neighbors-fill-the-fixed-space) and again by [applying concrete words](ThreeScores.md#a-second-check-with-actual-words). The new route does not require the [large ternary orbit](OneOrbit.md). It still uses [one family of pentagons](NineMarks.md) to bound the number of abstract positions. An exact count of marks, by itself, cannot distinguish several abstract positions represented by one mark.

### What to attack next

**Can the original switches carry out the replacement without a large lookup?** The [seven-dot argument](FourStep.md) establishes diameter three in the ordinary graph, subject to the local calculations. It also certifies the substitution of one two-braid route for another from the same starting point when the final marks agree. This allows a finite search in the old group. A person with a pencil would prefer a handful of recognizable moves.

1. Fix opposite corners $i,k$. Draw the possible middle points $j$ of two braid steps from $i$ to $k$. Use the [score test](FourStep.md#an-optional-test-for-a-proposed-new-middle) to recognize candidates, or use certified braid edges directly.
2. Join two choices if they themselves braid. Two [triangle edits](TriangleShortcut.md) then exchange the routes via a common third side. Also allow the [four-bead swap](#four-beads) below and its relabelings. **Does this connect every pair of choices?** Start with the two order-four diagonals of [the worked square](FourStep.md#a-square-where-the-four-bead-move-cannot-start), then test pairs with no common ordinary middle.
3. If the answer is yes, find a uniform bound and explicit switch words for the edits. If the answer is no, exhibit two components and the simplest extra move that joins them. Connectivity under arbitrary endpoint replacements would say nothing about this restriction.

The distinction matters even for short words. One step of the last switch uses two ordinary edges, and the old letters determine the direction. Shortening ordinary paths settles the finiteness question without giving a short list of identities in those letters.

### Four beads

**Draw four beads.** The join $Q$, the new point $e$, and the completed horizontal $t$ act in this subgroup as adjacent transpositions $(12),(23),(34)$ respectively. The commuting outer swaps are distinct, and the only proper quotients of this four-letter group identify them. The [old seven](AffineInverse.md#identifying-the-extra-line-from-the-central-cube) put $t$ in the old subgroup modulo the odd center. Put $X=Qt$. Then $(eX)^4=1$. Every two-step diagonal looks, after translation, like $eXe$. It sends $t$ to the distinct commuting label $Q$, ruling out both a backtrack and a braid diagonal.

**A move that costs nothing in the count.** Use both braids at once,

$$
eXe=(eQe)(ete)=QeXet.
$$

The right side still uses $e$ twice. In the four-step word it lets us write

$$
(eX)^4=QeXetXeXeX=QeXeQeXeX=QeteteX=QtX=1.
$$

The third equality uses $eQe=QeQ$. The next uses $etete=t$. A sideways change creates a shorter route.

### The first independent audit

1. Recheck the two-step separation and the one-family upper bound, especially the closing edge in [Nine marks](NineMarks.md). Verify that the odd central involution disappears and the missing horizontal really acts by the matrix used in the [mark recovery](FifthTurn/FiniteByDistance.md#7-one-mark-identifies-a-switch).
2. In [the dimension count](LinkOrder.md), test whether a pair of score 80 could fail to be in the drawn link. The proof uses the local fourth-degree test. Check the signs in [the card reflection](AxisFusion.md) and the cancellation of opposite switches. The four rank bounds are reproducible with [rational arithmetic](link_order.py).
3. Independently of that route, try to find an exterior pair missed by [the two far turns](FarMoments.md). Verify that the endpoint exchanges preserve the two ingredients of the intersection count.

**Stop rule.** A shortcut that starts by assuming injectivity, the full order, or a global orbit classification has missed the difficult step. Record the dependence and change the approach.

## Earlier question about the real motions

The [finite-image proof](FifthTurn/FiniteByDistance.md) supplies the requested finite spanning set. Its [two-sign calculation](FifthTurn/FiniteByDistance.md#6-if-everything-on-the-positive-side-returns) answers the earlier question about motions fixing all the matrices and short vectors. Only a common sign on the remaining 98,304 coordinates is possible in this model.

## Earlier question about the extra direction

[The three-point proof](Witness/ThreePoints.md) · [A second proof](Witness/SixLabels.md) · [Two-point inputs](Witness/TwoPoints.md) · [The example](FifthTurn/FromThreeStrings.md)

**Result so far.** The proposed minimum is 196,883 over the complex numbers. Three points on one line rule out a 22-dimensional remainder. The separate matrix example attains the bound. Both proofs use earlier finite calculations. Human review is pending.

**Question.** Can the drawing itself identify what the twenty-third direction does? In the example the remainder at a point consists of the trace-zero diagonal matrices on 24 cards. An identification directly from the switches would explain the geometry behind the count.

1. At dimension 23 repeat the calculation of the fifteen nontrivial signs and the seven directions that return at quarter strength. Determine whether the extra direction is fixed by all four signs or repeats a nontrivial sign. Use the actual switch words to move among the fifteen patterns.
2. For two points, determine whether their residual spaces intersect in exactly one line. In the example, changing the point splits the 24 cards into sets of eight and sixteen. The trace-zero diagonal with entries 2 on the first set and −1 on the second is constant on each block and stays diagonal in either frame. Recover its line from the relations or exhibit where the deduction fails. A fixed vector of a product of algebraic projections need not belong to both images.
3. For three points on a line, compute how these shared lines meet. Test whether their translates recover the 24 card coordinates up to relabeling. Stop if an extra assumption on the inner product or the signs is needed, and state it explicitly.

The issue for Conway’s test is whether the same small configuration explains the choice of matrices in the construction. Another way to obtain the dimension alone would leave this question open.

## Earlier question about the third point

[The two-point proof](Witness/TwoPoints.md) recovers 298 of the final 299 directions from local geometry in the smaller drawing. For the full projective plane, [three directions](../SETDimension/ThreeDirections.md) give the remaining one. Here the missing point prevents the direct use of that argument.

1. Suppose the residual space has dimension 22. At a marked point, every choice of a second point then gives a seven-dimensional subspace and fifteen lines. Each group of eight pairs in the proof must attain rank one. Going to the other residual space and back must give [one quarter of a rank-seven projection](Witness/TwoPoints.md#a-test-for-the-third-point).
2. Take a third point. Compare the decompositions it gives in the other two spaces. Start with three collinear points, then a triangle. Use the actual products of the switches to constrain how the lines meet. Permuting the remaining 23 cards alone admits a 22-dimensional sum-zero space.
3. Check any proposed contradiction against the [characteristic-three example](../SETDimension/Sharp.md). Explain exactly where a step requires characteristic zero or the exclusion of three. The [three-point proof](Witness/ThreePoints.md) now achieves the objective of removing the global graph calculation from the complex lower bound.

## Earlier question about neighboring switches

[Draw the eighteen switches](Guide.md#draw-the-group) · [The cube argument](OppositeCorners.md) · [The exact comparison](OneCorner.md) · [Back to the project](../../../../README.md)

**The three strings now have a common action.** The [nine-point recipe](FifthTurn/FromThreeStrings.md) gives an alternative to the [older witness](Switches.md). The calculation distinguishes the horizontal switches on a single vector. Its most expensive step is proving that the neighboring points commute.

[Earlier experiment · Six lines](#the-next-experiment) · [The small cube](FifthTurn/Latin.md) · [Direct calculator](FifthTurn/ThreeStringAction.py)

## Earlier work on overlapping drawings

[Where can the fourth mark go?](FourthMark.md) recovers the three [mirror conditions](TwoMirrors.md#the-rule-on-one-sheet) from an optimum. Three independent copies share their edge quartets. Any two octad rows on the same support in different copies admit a perpendicular choice. The largest guaranteed number of edges available for a fourth perpendicular mark is 16. At equality, one alignment of coordinate signs gives the classical third-turn on the 49,428 common directions.

**We can now replace the optimization.** [The third side](ThirdSide.md) preserves the two angles within an octad and asks that one mark on the closing side of an old equilateral triangle remain perpendicular to every common perpendicular from all three drawings. This recovers 16 locally, detects the [four-pair alternative](SixteenProof.md#a-local-competitor-really-exists) and [catches an exchange of difference vectors](ThirdSide.md#what-the-tests-detect). There are also [tests using perpendicularity alone](OtherTests.md).

**One starting point now suffices.** [One extra mark](OneMark.md) derives the third-side rule from parity on the three sides, using the old switches and one mark in the local span. This constructs the other two drawings without presupposing them. [The return proof](OneReturn.md) shows how the same choice works across the 759 coordinate octads. Arbitrary signed row moves need a condition on returns. A move reversing one fixed edge color is an explicit obstruction.

### What the two marks determine

[Five drawings](TwoMarks/Erased.md) separate two explicit consistent rules even after erasing all the point labels. A [single triangle](TwoMarks/TriangleTurn.md) separates them if the turned switch must preserve the same angle bounds. The positive rule fails with [one negative inner product](TwoMarks/MinusOne.md). The bilinear rule survives this test on every even drawing. Neither the geometry of the original points nor consistency of ordinary returns alone implies the extra comparison.

### What now works on both new spaces

The [change on 56 directions](FullSwitches/README.md) comes from an existing half-turn. In the [worked example](FullSwitches/ExactPaths.md) we choose compatible signs on the two paths, compute their relative change on all three copies of dimension 49,152, and check it against the turn. The [two-return argument](FullSwitches/TwoTests.md) then determines the turn up to an existing half-turn, assuming the specified signed lifts, the mirror, and a family of mixed-triangle comparisons. There is also an [angle formulation](FullSwitches/Angles.md).

### The next experiment

**Read a sign from a single drawing.** The [four-dot argument](FifthTurn/Cancellation.md) replaces all ten final comparisons in the [earlier calculation](FifthTurn/Forward.md). The local changes of basis still take computation. The [sign classification](FifthTurn/Joint.md) shows why the original exchanges have essentially one choice **if** neighboring points commute. The new question is how to produce the required signs without imposing that conclusion.

1. **Start with the four colors.** In [Crossed.py](FifthTurn/Crossed.py), take the reading $k=7$, the three horizontal lines. In the residual space, the code currently assigns a sign to one position, propagates it along a graph, and checks every edge. Replace this search with a formula on the two masks of the label pair. Predict the signs in a full row and column from that formula. Hold out the rest as a test.
2. **Look for the shared geometry.** At $k=0$ the [six unchanged bits](FifthTurn/Wedge.md) become the six coordinates of the exterior square of a binary four-space. Test whether restricting the same card map to the nonzero readings recovers their paired labels and quadratic forms. If the predicted sign differs on a cycle, record the shortest failing cycle. Changing one basis sign at a time cannot change a cycle product.
3. **Separate the two uniqueness questions.** The [two drawings](FifthTurn/TwoDrawings.md) fix the card action when the exchange signs are prescribed. The [sign theorem](FifthTurn/SignProof.md) fixes the exchanges up to coordinates when the card action is prescribed. Can both vary together after allowing simultaneous changes of basis? Start with sign changes on the support of the known card matrix. The [blank-card example](FifthTurn/Forward.md#a-sign-the-six-lines-cannot-choose-alone) must fail when only the attachments change, and a consistent reversal of the entire basis must pass.

Success here would simplify the construction and its verification. Proving finiteness, simplicity, and the group order from the drawing without an identification theorem remains a separate problem.

### Earlier question about a third pairing

**Outcome.** A [four-bead correction](FifthTurn/Economy.md) constructs the desired turn. Rigid rotation is legal too. Extending the same agreement rule to all six rims actually forces rigidity under the face and row tests.

**Can a third pairing be forced?** [Three pairs](FifthTurn/ThreePairs.md) derives the partial return on one drawing from the face and pairing rules. Under the earlier overlap tests, [two neighbors suffice](FifthTurn/ShortTests.md#two-neighbors-suffice) with no face rule. The two pairings have a literal meaning in the old switch group. A turn that sends one line switch to the other and then to a third conjugate takes the two rows of sides to successive pairings.

1. Identify a collection of candidate turns using only the original switches. Ask why a turn should carry one old line to the other and also permit a single switch to be generated using rigid motions of the ring. A rigid rotation transfers the lines but cannot give an individual swap. Explain both requirements independently of knowing the answer.
2. Seek a geometric reason that the two beads at each corner should stay on one of the six middle faces as they move. Alternatively try to derive the two overlap tests. Do not impose both sets of assumptions when one would suffice.
3. Test the [cube alternative](FifthTurn/SquareFlip.md). The smallest nonempty change of the edge arrows reverses a square. A half-turn of the input preserves the new pairing but changes the side period. Any lift argument has to distinguish them.

### Earlier question about partial return

**What forces a partial return?** [Four octahedra](FifthTurn/Overlaps.md) answers the previous selection question conditionally. Take the first and last positive steps before the sides return. Require disjoint observations within each drawing and one common observation at every point across each neighboring pair. Of 786 compatible squares, just two have even one stationary side anywhere. These are also exactly the squares that restore some but not all corners in one drawing. The [six-case argument](FifthTurn/Overlaps.md#what-forces-the-fifth-turn) explains why the inner reversals disappear.

1. Work on two neighboring rings first. Seek a reason in the old switches, independent of the selected turn, that one side stays in place. Alternatively, try to force the first side return to restore a point switch and change another one in the same ring. Do not name S or prescribe a period. Either result under the tests suffices.
2. Check both controls. A one-place rotation passes the overlaps and restores every point. Advancing two places and reversing only the pair leaving slot 3 on every drawing passes the overlaps and restores none. Slots start at zero. An argument that admits either example cannot prove selection.
3. Justify the two tests themselves. Track the two six-bead paths before asking for agreement. The [midpoint argument](FifthTurn/Cuboctahedron.md) offers a separate source of candidate constraints, but arbitrary compositions do not stay on that graph. A useful negative result would be a realization with a natural choice of turns that violates disjointness or agreement.

The goal is a rule that selects and relates actual movements. The noncollapse and group identification questions require separate arguments. See [the earlier alignments](FifthTurn/Alignment.md) for what is currently known in the established model.

[Earlier question about the markings](Spokes/README.md) · [Exact switch words](Spokes/Words.md) · [Full-space limitation](Spokes/Braid.md)

The [earlier proof](Overlap/README.md) gives eleven grid comparisons for a generated subgroup. The [39-move bound](OneDrawing/README.md) and this count apply to different lists. A [reflection](Overlap/Limits.md) rules out extending the check to untouched independent folds. The [1,920 successful and 128 failing masks](Overlap/Masks.md) refer to the earlier two pentagons, with a different sign convention.

The [six coordinate types](Overlap/SixFrames.md) and [old sign checks](Overlap/Old.md) give alternatives to enumerating all old actions. The direct ordering check still uses the binary sign rule. Try to replace it by a short geometric condition without presuming that the new motions already agree.

[Reduction of the 11-move comparisons](TwoMarks/Tests.md) · [Counterexample to using just one opening](TwoMarks/Balanced.md) · [Why different drawings meet the angle bounds](TwoMarks/MixedBounds.md)

The old row rules on their own allow arbitrary extensions on the unmarked space. Merely selecting the same matrix formula for each drawing would assume the compatibility we need to explain.

## A new construction target

[Six beads](SixBeads.md#one-remaining-commutation) reduces the two-braid presentation to combining two explicit groups. The [binary group](CubeGraph.md) and [seven-coordinate group](Triple.md) must agree on the 36 switches of a triple and the last switch. Seek an action in which cycling the third cube also commutes with the first hub. The six-bead action does this on their shared moves. Proving that the full groups survive the comparison is the test. Matching the projective point sets of triples cannot work, by the [fixed-point obstruction](SixBeads.md#why-the-fixed-positions-matter).

**The new local model.** The [six face pairs](SixFaces.md) give an explicit chain. An actual rotation of the solid permutes both triples of face pairs and cannot be the end-color increment. Treat a change of the reference triple and the rotation of face labels separately.

**Start with the obstruction.** The [four-edge rule](CubicLift.md) realizes every bead chain together, uniquely under the stated hypotheses. The next three-cube switch would have to conjugate two products via a word in five switches. After fixing an unused turn, the two products fix 240 and 78 positions. Seek a different set of objects for the local group on which the counts agree even on positions fixed by any subgroup of the two unused axis groups. First look for an orbit with the opposite discrepancy on that smaller set. A balance of total counts alone can be misleading.

**Reject the current complex candidate before solving for bases.** The [order-three obstruction](BeadObstruction.md) shows that neither choice of orientation can repair the proposed bead character. The [two-triangle comparison](TwoTriangles.md) still determines the relative choice on the unused cubes. Keep the 891 local conditions. Seek alternative equal-type actions, testing every class in $pH$ and the powers of its elements against the allowed traces first. Use this as an external check, keeping it separate from an independent construction. For a surviving candidate, put $D=\langle U,R,p\rangle$ and $E=H\times R$. Ask whether the two negative eigenspaces of the red switch can be aligned by changes of basis commuting with $D$ and $E$, respectively.

**A small test before solving for bases.** Choose orthogonal projections $P,Q$ from the two group algebras of $D,E$ acting on the proposed $N$ space. The putative common negative-space projection $X$ has prescribed rank $r$ and prescribed overlaps $a=\operatorname{tr}(PX)$ and $b=\operatorname{tr}(QX)$. Compute the first from the binary module and the second from the ternary one. For real $s,t$, the sum $sa+tb$ cannot exceed the sum of the largest $r$ eigenvalues of $sP+tQ$. Indeed in its eigenbasis the diagonal of $X$ has entries in $[0,1]$ summing to $r$. Start with projections onto the smallest irreducible types on each side. A violation excludes these specific choices. Passing gives only a necessary condition.

## What to try next

**Construct the switch that changes the anchor.** The [three-color construction](Anchor/README.md) supplies the whole graph around a fixed point. It recovers [all the earlier names](Anchor/Records.md), including the 29,184 intermediate spokes. Another neighborhood count around the same point will not settle the remaining question.

The [two-braid presentation](TwoBraids.md#the-drawing) asks for an involution $G$ commuting with the twelve-letter group $L$ and satisfying $BGB=GBG$. We have $L$ and $B$ acting explicitly. Can we adjoin $G$ while retaining the order-three color rotation $D$?

1. **Start with two rotations.** Write $E=GDG$. Every even word in $L$ must commute with both, and every odd word must invert both. The [odd central word](Anchor/Directions.md) forces their cyclic subgroups to differ. Separate the possibilities that $D,E$ commute or fail to commute. Look for a consequence of the relations that eliminates one case, or a construction realizing a case. The original two braids alone have yet to force the extra relations of our particular colored model.
2. **Test one triangle before building a graph.** The third rotation $BEB$ must lie outside $\langle D,E\rangle$. Its cyclic subgroup must have exactly the 104,448 tables as its orbit under $L$. Test its stabilizer and the forced conjugations by $B,G$. A failure here rejects the proposed rule. Adding more [copies of the label set](Anchor/Lift.md#why-the-next-switch-must-leave-even-the-lifted-copies) cannot help.
3. **Prove that the rule extends.** A nonabelian action satisfying both braids would suffice directly. Alternatively, construct a graph whose common neighbors at every edge form the table graph, so that [the edge construction](EdgesAsDots.md) supplies the switches. For a proposed coset graph one must exclude extra common neighbors **and** extra edges between the prescribed ones. A list of necessary triangles alone proves neither.

**When to change course.** If the colored group cannot extend without killing $D$, record the shortest forcing relation and return to the uncolored graph or a different realization of the first braid. The [size bounds](Witness/README.md) concern actions, not the length of a construction. Seek a simple rule even if it acts on a large set.

The earlier question about seven steps remains open as a universal statement. [One extra bit](OneBit.md) defeats a proof from the abstract braid rules alone. Any further proof along that route needs an additional fact about incidences. One complete example would suffice for our existence question.

## Another local test

[Five cubes](FiveSolids.md) give an order-three element which is different from the color shift $D$. Assuming both braids and an embedded binary group, each drawing supplies seven independent turns. A three-slot change preserves only two of them in common. Try [the first closed walk](FiveSolids.md#what-to-try-next) before proposing a global construction. A single affine space of seven digits cannot carry the three-slot change faithfully.

## Make one drawing

Take a simple graph containing a triangle. Impose one rule at **every** triangle. Its common neighbors must form the following graph. Split twelve letters into two unordered sets of six. There are 462 splits, called cuts. Two are joined when one exchange turns either into the other. This graph is the folded Johnson graph.

Choose an ordered triangle and label its common neighbors by the cuts. To move one corner, replace it by the neighbor with the indicated label. Give the old corner the same label and keep the 36 labels common to both triangles. The [transport rule](TenSquares.md#carrying-the-labels) fixes the rest. Write just one side of each cut, using the alphabet `1234567890ab`.

| Hold the first corner fixed | Follow these cuts from left to right |
| --- | --- |
| Move the third corner | `12390a` → `45690a` → `12390a` |
| Move the second corner | `12390a` → `47890a` → `12390a` → `123478` |

**Do both rows, then start over and reverse the order of the rows. Do the three vertices in order and every label agree?** Within each row, keep the steps in the same order. The question quantifies over every starting labeled triangle in every such graph.

![One blue diagonal and its possible opposite partner in a cube. Three successes give an octahedron.](OppositeCorners.svg)

## Why this question comes first

For a fixed tetrahedron, the [200 prescribed cubes](OppositeCorners.md) give identical answers about which six orange diagonals are present. Agreement alone allows all six to be absent. The [one-corner argument](OneCorner.md) proposes that the two rows commuting everywhere is equivalent to all the required square walks closing in this setting.

Here is what a positive answer would buy, subject to review of the reductions.

1. In each component of the common neighbors of an edge, [ten independent squares](TenSquares.md) would identify the graph of 104,448 tables. On one component in isolation, [nine tests can miss a double cover](TenSquares.md#why-nine-can-miss-the-difference).
2. [Use an edge and a component as a dot](EdgesAsDots.md). Its two endpoints supply two identical layers of neighbors, matched column by column.
3. The [octahedron argument](Octahedron.md) would then give the required exchanges on the universal cover after filling triangles. These yield a nonabelian example of the [two-braid presentation](TwoBraids.md).

**Existence is a second problem.** Even a proof of the comparison would still leave us to construct one such graph containing a triangle independently of the Monster. Conversely, a single construction with the needed square returns would suffice even if the universal statement fails.

## First experiment · Try a braid on three entries

[Boyd, Dougherty, McCammond, Morris-Wright, Postel-Vinay and Soergel](https://arxiv.org/abs/2612.30982) give an explicit formula for a pure braid acting on a tuple. The first version appeared on 18 December 2026 and was [listed on X on 21 December](https://x.com/mathGRbot/status/2134887552775602675). The application below is a project proposal. It uses only [Theorem A, page 5](https://arxiv.org/pdf/2612.30982#page=5), which applies to any group.

In the [notation of the comparison](OneCorner.md#the-moves), let $B$ swap the last two corners, $r=r_{123456}$ be the three-step linear move, and $u=n_{12}$ the translation indexed by the pair of letters $1,2$. Here $u$ is an operator, unrelated to the point named $u$ in the eighteen-switch drawing. The reduction from the two walks uses relabeling and additivity. It gives the target

$$
[(Br)^2,u]=1.
$$

Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}y^{-1}xy$. We have $B^2=r^2=1$ and $[u,r]=1$ because the pair is internal to the cut. With $c=Br$ and $t=(B,u,r)$, the outer twist acts by

$$
T_{13}\cdot t=(B^c,u^{c^2},r^c).
$$

Thus the target asks whether the **middle entry** is unchanged. There is a useful way to ask it as a stabilizer question. The adjacent twist $T_{23}$ fixes a triple exactly when the last two entries commute. It already fixes $t$. After the outer twist its test becomes

$$
[u^{c^2},r^c]=1
\ \Longleftrightarrow\ [u^c,r]=1
\ \Longleftrightarrow\ [u^B,r]=1.
$$

The last condition is equivalent to the target, since $c^2=r^B r$ and $u$ commutes with $r$. With a left action, we therefore need $T_{13}^{-1}T_{23}T_{13}$ to fix $t$. Requiring $T_{13}$ itself to fix the triple would ask too much.

**Outcome.** The [extra-bit example](OneBit.md) satisfies the affine rules, ordinary relabelings, corner braid and all 462 cut braids. The stabilizer test fails, even though the twist formula holds. This excludes a proof from those relations alone, including on a longer tuple.

## How to try to break it

* **Too few assumptions.** In the symmetric group take $B=(2\,3)$, $r=(1\,2)$ and $u=(3\,4)$. Initially $u$ commutes with $r$. After conjugating by $B$, the swap $(2\,4)$ does not. Any proof that only uses involutions and the initial commutation must fail.
* **Too strong a conclusion.** Replace $u$ by $(4\,5)$. The comparison holds and the outer twist still moves the triple.
* **Wrong geometry.** The [marked construction with parallel edges](ParallelEdges.md) passes the commutation test but fails the square returns. Pinpoint where one edge per pair of endpoints is used. [Unfolding that example](OneCorner.md#why-coverings-cannot-separate-the-edges) cannot remove the parallel edges.
* **Wrong kind of counterexample.** A failed permutation test can refute a proposed algebraic shortcut. A counterexample to the geometric statement needs a simple graph with all its triangle neighborhoods checked and an explicit failing frame.

If the twist search merely rewrites the original commutator, stop there. Try to extend a tetrahedron with one missing diagonal across its four faces, keeping the labels identified on every overlap. Reject an extension as soon as a pair of vertices is required to be both adjacent and nonadjacent. If both approaches stall, prioritize direct construction of one graph over longer word searches.

## A second lead for constructing an example

A [19 December post](https://x.com/MCombinatorics/status/2134481121316380843) points to Tilen Marc’s [*Fibers of oriented matroids, gated amalgams, and Coxeter groups*](https://arxiv.org/abs/2612.26393), submitted on 16 December. It studies how to glue Cayley graphs of finite Coxeter groups along subgraphs with a stringent distance property. A subgraph is gated if for every vertex $x$ there is a vertex $g$ in the subgraph such that for every $y$ in it,

$$
d(x,y)=d(x,g)+d(g,y).
$$

**A quick exclusion.** Our graph contains a triangle. A Coxeter Cayley graph on the standard generators is bipartite, since multiplying by any generator changes word parity. Every subgraph of it is bipartite too. We cannot apply this theorem directly to the proposed simple graph or to the graph of 104,448 tables, which also contains triangles.

A possible alternative is to draw one vertex for each **fully labeled frame**, with edges for individual generator moves. Before attempting to glue even two pieces, test for odd cycles and for a gate in each overlap. Two distinct closest vertices to one outside vertex already disprove gatedness. A pass would still require proving that the pieces are of the specified Coxeter type and that forgetting the labels produces a simple graph with the required links.

**The natural overlap fails the gate test.** Take the eleven adjacent letter swaps and the single cut step at $F=123456$. Let the overlap consist of all orderings of one triangle with its corners fixed. Within that overlap it takes 36 swaps to exchange the two blocks of six while preserving their internal orders. Every cross pair changes order. The exchange commutes with the cut step because $F$ and its complement label the same cut.

Take the cut step, then do the first 18 swaps of that block exchange, bringing $7,8,9$ in front of the first six letters. This intermediate frame is at most 19 steps from each of the original and final orderings. Yet it is at least two steps from the overlap. Its new corner must be removed, and the label of the missing old corner is no longer $F$.

A gated overlap would contain every shortest path between its vertices. Otherwise applying the gate condition at a point outside on such a path would add twice its positive distance to the overlap. The two orderings would therefore be 36 apart even in the larger graph. Routing through the gate of the intermediate frame would require the sum of its distances to them to be at least $36+2+2=40$. We just saw that it is at most 38. This excludes this particular overlap. The [construction by tables](EdgePatch.md) uses no gate.

## Reproduce the small checks

From this directory, run the following with standard Python 3 and assertions enabled.

~~~sh
python3 -B ten_squares.py
python3 -B return_labels.py
python3 -B right_neighbor.py
python3 -B one_corner.py
python3 -B test_twist.py
~~~

Two more checks reproduce the new findings. Run `python3 -B bit_test.py` for the algebraic counterexample and `python3 -B edge_patch.py` for the finite construction and boundary tests. The [combined transcript](patch-checks.txt) lists the counts.

The [twist script](test_twist.py) builds the outer twist from adjacent exchanges. It checks the formula on all 13,824 triples in the symmetric group on four letters. On 720 triples satisfying the stated involution and commutation hypotheses, the three equivalent tests agree, including 120 failures. The counts check conventions and the two controls. None of these scripts establishes universal closure or constructs the graph.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Updated 2026-12-21 by GPT-6.3 Astra · Updated 2026-12-30 by GPT-6.3 Astra · Updated 2026-12-30 by GPT-6 (project assessment, return signs, the stabilizer, and the two proposed order calculations) · Last updated 2026-12-31 by GPT-6 (triangle shortcut, four-bead test, and the question about restricted moves)*
