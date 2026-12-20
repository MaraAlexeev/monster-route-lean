# The route to the Monster

*In memory of John Horton Conway.*

**[Start with the thirteen-point plane](https://maraalexeev.github.io/monster-route-lean/)** · [Proofs and computations](https://maraalexeev.github.io/monster-route-lean/two-lines.html) · [Interactive orbifold paper](https://maraalexeev.github.io/monster-route-lean/route.html) · [Research guide](https://maraalexeev.github.io/monster-route-lean/research.html) · [Works cited](Illustrated/Paper.md#works-cited) · [Download the interactive paper](https://github.com/MaraAlexeev/monster-route-lean/raw/refs/heads/main/docs/route.html) · [Lean proof (ZIP)](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip)

## TLDR for experts

**[Read the short guide to eighteen switches and five marks](Classical/Calculations/Plane/TwoHexagons/Guide.md).** The definition fits on a page. The proposed proof is longer and computer-assisted. The guide separates the nonabelian example, the proof of finiteness and simplicity, the order calculation and the identification by name.

**[Why a fourth step is impossible](Classical/Calculations/Plane/TwoHexagons/CrossSupport.md).** If two commuting turns reached an extra position, two sets of neighbors would have a negative intersection size. This leads to a short diameter proof. For the order calculation, [four divisibility conditions](Classical/Calculations/Plane/TwoHexagons/SeventySeven.md) force 77 circles, and [a two-by-two determinant](Classical/Calculations/Plane/TwoHexagons/OneMinor.md) selects the triangle counts from 78 candidates.

**[One swap and eleven pairs](Classical/Calculations/Plane/TwoHexagons/OneSwap.md).** A frame contains 23 commuting switches. To show that its square is independent of the construction, the critical case reduces to pairing 22 of them. Every two pairs would have to belong to a unique triple. There are 55 choices, and three does not divide 55. The same [frame geometry](Classical/Calculations/Plane/TwoHexagons/Contact.md) gives [nine independent binary choices](Classical/Calculations/Plane/TwoHexagons/FrameRank.md) for the 512 opposite frames. This simplifies the [two-dot stabilizer calculation](Classical/Calculations/Plane/TwoHexagons/KeepBoth.md).

**[Compute with eighteen switches](https://maraalexeev.github.io/monster-route-lean/#five-dots).** A [single C++ file](Classical/Calculations/Plane/TwoHexagons/switches.cpp) constructs a nonabelian model from the diagram and checks the relations. The [five-dot test](Classical/Calculations/Plane/TwoHexagons/FiveDots.md) uses the nine-position proof to decide equality of arbitrary words. It distinguishes the odd central involution from the identity. Both arguments are proposed for human review.

**[From nine positions to multiplication](https://maraalexeev.github.io/monster-route-lean/#nine-positions).** A proposed computer-assisted proof counts the [eighteen-switch graph](Classical/Calculations/Plane/TwoHexagons/NineRows.md) without assuming the global order or traversing a large vector orbit. [Two Fano planes on 21 dots](Classical/Calculations/Plane/TwoHexagons/FanoPairs.md) explain [why nine lines propagate](Classical/Calculations/Plane/TwoHexagons/NineOpposites.md) to form [a generalized hexagon with 819 points](Classical/Calculations/Plane/TwoHexagons/NineLines.md). A nine-by-nine matrix gives [196,883 dimensions](Classical/Calculations/Plane/TwoHexagons/NineSpectrum.md). With a specified unit in one extra dimension, requiring the lifted vertices to be idempotents [forces their multiplication](Classical/Calculations/Plane/TwoHexagons/ForcedProduct.md). [Two fourth-degree tests](Classical/Calculations/Plane/TwoHexagons/TwoQuartics.md) recover the original vertices and give [the full real automorphism group](Classical/Calculations/Plane/TwoHexagons/ThirteenTest.md#why-every-automorphism-comes-from-the-drawing). One test locates a neighbor. The other compares the pairs around that neighbor. The derivation uses earlier local computations, a nonabelian matrix witness and [six identities for pairs of axes](Classical/Calculations/Plane/TwoHexagons/PairValues.md). Independent human review is pending.

**[One orbit determines the order](https://maraalexeev.github.io/monster-route-lean/#one-orbit).** In the eighteen-switch graph, one family of pentagons gives an upper bound on the index. A [ternary vector orbit](Classical/Calculations/Plane/TwoHexagons/ShortPairs.md) of size 97,239,461,142,009,186,000 divides that index. Twice the orbit size is too large. [This forces the index and hence the order](Classical/Calculations/Plane/TwoHexagons/OneOrbit.md). The proposed proof is computer-assisted and awaits human review. The [replay](Classical/Calculations/Plane/TwoHexagons/order_from_orbit.py) checks 123 triangles using NumPy. The earlier graph and matrix lemmas are separate inputs.

**[Seven dots suffice](Classical/Calculations/Plane/TwoHexagons/LocalCount.md).** Each switch fixes exactly the span of its neighbors. Take seven commuting switches with product one. They cannot all negate the same direction, so the seven neighborhoods together span the entire space. This proves finiteness for seventeen switches. Averaging a vector with its image under a switch counts [648 two-step paths](Classical/Calculations/Plane/TwoHexagons/MixedRules.md#the-unsigned-entries) to a marked endpoint. From there the [spectral count](Classical/Calculations/Plane/TwoHexagons/TwoStepsEnough.md#5-the-number-of-vertices) gives 13,571,955,000 opposite pairs and the stabilizer order.

**[One sign change and a rotation](Classical/Calculations/Plane/TwoHexagons/LocalPair.md).** These generate the local group in the matrix construction. A single line in a three-way intersection explains how to reach every frame. The [shorter orbit count](Classical/Calculations/Plane/TwoHexagons/ShortPairs.md) distinguishes all 251 cases by two counts of nonzero entries. We prove coverage with the same two starting pairs on all twelve rows, without traversing 8,292,375 frames per row or using the local group order. [Replay with explicit words](Classical/Calculations/Plane/TwoHexagons/marked_order.txt) using `python3 -B order_from_orbit.py --marked` in [TwoHexagons](Classical/Calculations/Plane/TwoHexagons/).

**[Two hexagons need one comparison](Classical/Calculations/Plane/TwoHexagons/OneComparison.md).** On just twelve switches, comparing two lines already forces the corresponding comparison of two points. A [single program](Classical/Calculations/Plane/TwoHexagons/one_table.cpp) counts 1,080 conjugates at twelve, 31,671 at thirteen and the same 31,671 at fourteen. The extra switch is a word in the others. This lets the order argument use [one affine plane](Classical/Calculations/Plane/TwoHexagons/AffineWitness.md) without checking 468 rings. [Nine vectors](Classical/Calculations/Plane/TwoHexagons/NineMarks.md) shorten the pentagon bound.

**[Why enough pentagons force finiteness](https://maraalexeev.github.io/monster-route-lean/#half).** In the eighteen-switch presentation modulo its odd central involution, three families of pentagons give internal neighbor fraction $0.56041$ on a six-list. A signed triangle calculation gives the threshold $26/47$. [Averaging over neighbors](Classical/Calculations/Plane/TwoHexagons/EnoughPentagons.md) then forces every such list to contain more than half the vertices. This gives diameter at most four and, with [local separation](Classical/Calculations/Plane/TwoHexagons/OneDot.md), a proposed direct proof of finiteness and simplicity. It uses earlier computer-assisted lemmas and a separate [noncollapse witness](Classical/Calculations/Plane/TwoHexagons/FiveSizes.md#noncollapse-and-a-single-class). The classical identification names the group. The orbit argument above adds explicit matrices to determine the order.

**[Seven families of pentagons](https://maraalexeev.github.io/monster-route-lean/#pentagons).** A proposed [count from the switch rules](Classical/Calculations/Plane/TwoHexagons/Pentagons.md) reaches **68.2383%** for the central comparison in the [five-step test](Classical/Calculations/Plane/TwoHexagons/FiveSteps.md). The last family uses [three pairings on four letters](Classical/Calculations/Plane/TwoHexagons/FiveLetters.md) and [23 elementary moves](Classical/Calculations/Plane/TwoHexagons/TenPairs.md). The [two outside overlaps](Classical/Calculations/Plane/TwoHexagons/Outside.md) each exceed **66.19%** in the proposed proof. Human review is pending.

*AI-generated by GPT-6.3 Astra · Created 2026-12-19 · Last updated 2026-12-20*

**[A simple quotient from two dots](https://maraalexeev.github.io/monster-route-lean/#fixed-dots).** At eighteen switches, [one persistent dot](Classical/Calculations/Plane/TwoHexagons/OneFixed.md) suffices for finiteness on 142,155 frames in all three colors. Two persistent dots leave 891 frames. A proposed [five-family argument](Classical/Calculations/Plane/TwoHexagons/FiveFamilies.md) counts [3,968,055 conjugates and proves simplicity modulo the center](Classical/Calculations/Plane/TwoHexagons/FiveSizes.md). [Contracting triangles](Classical/Calculations/Plane/TwoHexagons/TriangleLift.md) gives the quotient order 76,532,479,683,774,853,939,200, matching ²E₆(2). These are computer-assisted subgroup results awaiting human review. The averaging argument above removes the fixed-dot restriction.

**[Count the possible endings](https://maraalexeev.github.io/monster-route-lean/#last-frames).** A proposed [direct finiteness proof](Classical/Calculations/Plane/TwoHexagons/LastFrames.md) reaches fifteen switches, hence seventeen by reversal. Read a shortest word. At each step, the total weight of its possible endings increases. Count a square once and a circle 64 times. That ratio comes from two of the [27 cases](Classical/Calculations/Plane/TwoHexagons/EndingTests.md). We can [expose three common dots](Classical/Calculations/Plane/TwoHexagons/Expose.md) at constant length in every sufficiently long frame word. The proof is computer-assisted and awaits human review. The next step is the exterior point that leads to the Monster.

**[The eighteenth switch gives three colors](https://maraalexeev.github.io/monster-route-lean/#eighteen).** Modulo a central involution, two colors on one frame give the third. On different frames with three common dots, the [mixed commutator](Classical/Calculations/Plane/TwoHexagons/ThreeColors.md) is the product of the three shared switches. In a [27-frame calculation](Classical/Calculations/Plane/TwoHexagons/FortyFive.md), 30 inputs compete for six endings. Their multiplicities as conjugates of a color swap are 6, 6, 6, 6, 3, 3. The resulting count works locally. The separate global argument above uses pentagons and triangles.

**[Four dots determine three more](https://maraalexeev.github.io/monster-route-lean/#four-dots).** At fourteen switches, a [direct calculation](Classical/Calculations/Plane/TwoHexagons/Order.md) gives the exact order and proves simplicity of the even subgroup without Ivanov’s theorems. A frame of 23 commuting switches gives [a short derivation of the binary Golay code](Classical/Calculations/Plane/TwoHexagons/FourDots.md). At fifteen switches we can label [4,502,191,005 conjugates by frames with one mark](Classical/Calculations/Plane/TwoHexagons/Frames.md). Proposed computer-assisted proofs for human review.

**[Four moves leave two dots](https://maraalexeev.github.io/monster-route-lean/#two-dots).** When two frames share exactly two dots, alternating their operations twice each [gives the two shared switches](Classical/Calculations/Plane/TwoHexagons/MarkedMoves.md) up to a fixed central factor. Fix three dots instead. The 27 frames through them generate [exactly 64 operations](Classical/Calculations/Plane/TwoHexagons/ThroughThree.md). We have [all 16 frame-pair orders](Classical/Calculations/Plane/TwoHexagons/FramePositions.md) and [all 13 circle cases](Classical/Calculations/Plane/TwoHexagons/CircleProducts.md). A further move produces [at least 36,452,352 switches outside the original list](Classical/Calculations/Plane/TwoHexagons/Escapes.md).

**[Five moves and three shared dots](https://maraalexeev.github.io/monster-route-lean/#shortening).** In a sequence of at least five frame operations, one adjacent pair with exactly three shared dots [guarantees a shorter expression](Classical/Calculations/Plane/TwoHexagons/EndCircles.md). We count frame operations, allowing old switches and a common central factor for free. The key is to [redraw the pair](Classical/Calculations/Plane/TwoHexagons/CrossTriples.md) so it can [move along the sequence](Classical/Calculations/Plane/TwoHexagons/Carry.md). [Three moves can be necessary](Classical/Calculations/Plane/TwoHexagons/NeedThree.md). The [repeating triangle](Classical/Calculations/Plane/TwoHexagons/Frozen.md) illustrates why some simple rewrites fail. [A fourth frame](Classical/Calculations/Plane/TwoHexagons/TrianglePivot.md) shortens it.

**[Two strings of beads and one commutation](Classical/Calculations/Plane/TwoHexagons/Reversal.md).** Two new line switches centralize 27 common old switches. With just their mutual commutation omitted, their product has infinite order. Restoring it makes one a conjugate of the other by two simultaneous reversals. The seventeen-switch presentation is still $Y_{433}$. [Adding exterior points](Classical/Calculations/Plane/TwoHexagons/Completion.md) exhibits $Y_{443}$ and $Y_{444}$ directly. The even words at eighteen switches give the Monster by Ivanov’s theorem. The proposed argument awaits human review.

**[Five points force a period of four](Classical/Calculations/Plane/TwoHexagons/Five.md).** Two parallel reflections in a five-switch cross allow unlimited translation. Inside the fifteen-switch drawing the translation has order four. [Eight beads](Classical/Calculations/Plane/TwoHexagons/S8.md) give ten triangles with the same sum. A [separate change of generators](Classical/Calculations/Plane/TwoHexagons/Tree15.md) gives Ivanov’s $Y_{433}$, the direct product of a group of order two and the double cover of the Baby Monster. [Adding two lines](Classical/Calculations/Plane/TwoHexagons/TwoJoins.md) shows why these lines cannot extend separate arms of that tree.

**[Two hexagons and a forced switch](Classical/Calculations/Plane/TwoHexagons/Start.md).** With two crossing comparisons, the twelve-switch diagram has [1,080 conjugates](Classical/Calculations/Plane/TwoHexagons/Twelve.md). Adding the line through $A,u$ exposes an $E_8$ diagram and gives [31,671 conjugates](Classical/Calculations/Plane/TwoHexagons/Thirteen.md). A [second argument](Classical/Calculations/Plane/TwoHexagons/Y432.md) derives the spider relation and identifies the group as $C_2\times\mathrm{Fi}_{23}$ by Ivanov’s theorem. The [opposite line](Classical/Calculations/Plane/TwoHexagons/Opposite.md) adds no new generator. Five line equations on a 3-by-3 grid finish the proof. The proposed proofs await human review.

*AI-generated by GPT-6.3 Astra · Created 2026-12-18 · Last updated 2026-12-18*

**[One braid in the thirteen-point plane](https://maraalexeev.github.io/monster-route-lean/#braid).** In the incidence Coxeter group of the plane of order three, take the product $X$ of any two line generators and the product $Y$ of the six points on exactly one of them. We propose that imposing $XYX=YXY$ once gives the same quotient as all 468 Conway–Simons deflations. The [certificate](https://maraalexeev.github.io/monster-route-lean/two-lines.html#Certificate-md) handles one ring. Propagation is by hand. Identifying the group as the Bimonster uses Conway–Simons.

**[Moving the origin](https://maraalexeev.github.io/monster-route-lean/#origin).** In the nine-point version of Conway’s game, only 48 of 7,920 puzzle returns act integrally on the original twelve eigenlines. Another 384 work on the 81 operations shared by two choices of origin. Their finite realization uses affine changes of coordinates. [An infinite realization](https://maraalexeev.github.io/monster-route-lean/two-lines.html#Choice-md) passes the same local test.

**[The point stabilizer](https://maraalexeev.github.io/monster-route-lean/two-lines.html#Cusp-md).** We propose that every nonabelian quotient of the orbifold braid group is faithful on a subgroup of order 314,928. Two conjugates of one phase give a plane translation. The remaining problem for this approach is to show directly that the meridian squares leave a nonabelian quotient. The classical arguments await independent human review.

**[Four mirrors and three roots](https://maraalexeev.github.io/monster-route-lean/#cubic).** A cubic assigns the same third transposition to two extra mirrors at each incidence. In the ball of height below 11 we propose that the group of ordinary loops subject to this local rule and full-circle involutions is exactly the infinite incidence Coxeter group. The [count and access proof](Classical/Calculations/Plane/TwoLines/CompleteBall.md) covers all 754 mirrors. Some larger finite ball must impose additional relations.

**[The route theorem](Illustrated/Paper.md#statements).** Starting with three copies of $V_{E_8}$, every sequence of [allowed cyclic orbifolds](Illustrated/Paper.md#rule) that ends with finite symmetry leads to Moonshine and its full group, the Monster. The shortest route takes two steps through the Leech lattice theory. [Lean verifies the specified family](Illustrated/Paper.md#verification). Unrestricted Moonshine uniqueness remains open.

*Research summary · Original AI model unverified · Created 2026-12-15 · Revised 2026-12-17 by GPT-6.3 Astra · Last updated 2026-12-18 by GPT-6 (variant unverified)*

<!-- end expert summary -->

## Proposed next experiment

Find a bounded region forcing one twelve-cycle end swap, while two adjacent generators still fail to commute. A [finite transition](Classical/Calculations/Plane/TwoLines/Limit.md) must occur, but the current proof gives no upper bound on its height. Establishing noncommutation at arbitrarily large radii would prove directly that the [constant phase](Classical/Calculations/Plane/TwoLines/Cusp.md) survives the meridian squares. [Try the cubic](https://maraalexeev.github.io/monster-route-lean/#cubic).

[One-comparison proof](Classical/Calculations/Plane/TwoLines/Proof.md) · [Two completions](Classical/Calculations/Plane/TwoLines/Pencil.md) · [One-move cover](Classical/Calculations/Plane/TwoLines/Hole.md) · [Loop calculation and obstruction](Classical/Calculations/Plane/TwoLines/Loops.md) · [Reproduce the checks](Classical/Calculations/Plane/TwoLines/README.md#reproduce-the-finite-steps)

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-18 · Last updated 2026-12-18*

**[Why weight two?](https://maraalexeev.github.io/monster-route-lean/weight-two.html)** A shortest line in the Leech lattice supplies two states of the same energy. Together they determine Moonshine. The [genus-14 calculation](Classical/WeightTwo/README.md) separates the 71 standard examples. Whether these exhaust the possibilities remains open. [Earlier tests and counterexamples](Classical/Tests/README.md)

**Continuing this research?** [Start with the research handoff](ResearchStatus.md) for results, counterexamples and the first open step in each approach. The [mathematics and physics survey](Classical/ResearchConnections.md) gives thirteen research questions, with sources and tests. The [circle and symmetry argument](Classical/CircleAndMonster.md) is a separate classical proposal for review.

## One SET and 468 loops

[![Remove the three solid cards. The six surviving cards and their rows and columns form one twelve-switch loop.](Classical/Papers/figures/set-loop.svg)](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop)

**[Trace the loop, swap the beads and color the seven dots](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop).** Remove cards 1, 5 and 9. The six that remain give a twelve-switch loop. In the specified ternary model, two crayons explain how 4,692 exact checks cover 196,884 basis vectors. A switch exchanges the copies, and three verified symmetries carry the result to all 468 loops.

The identification of the Bimonster and its Monster factor uses the Conway–Simons theorem. Why the geometry should force the matrix rules remains open.

[Matrix proof](Classical/Calculations/Plane/SetLoop/Proof.md) · [Monster factor](Classical/Calculations/Plane/SetLoop/Clock.md) · [Reproduce the checks](Classical/Calculations/Plane/SetLoop/README.md#reproduce-the-result)

*SET section and drawing · AI-generated by GPT-6.3 Astra · Created 2026-12-17 · Last updated 2026-12-17*

## Read the mathematics

* [The dimension bound](Classical/Calculations/Plane/SETDimension/Sharp.md) asks why the switch relations already require 196,882 dimensions over the field of three elements for a nontrivial action of the even words. [One edge of a cube](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-edge) explains how to recover signs within the specified representation.
* [Thirteen points and fifteen primes](https://maraalexeev.github.io/monster-route-lean/thirteen.html) compares the order calculation with a formula using supersingular elliptic curves. [All classical papers](https://maraalexeev.github.io/monster-route-lean/papers.html)


* **[From one direction to 24 coordinates](https://maraalexeev.github.io/monster-route-lean/one-direction.html)** Measure how much of a unit vector’s square lies perpendicular to it. The proposed proof bounds this squared length by 8. A value within $10^{-9}$ of 8 would suffice for reconstruction. The [antipodal argument](https://maraalexeev.github.io/monster-route-lean/antipodal.html) gives a maximum strictly above 0.56. [Arguments and exact checks](Classical/OneDirection/README.md)

* **[The shortest route](Illustrated/Paper.md#currents)** requires three copies of $V_{E_8}$ and two steps through the Leech lattice theory, with optimal orders 30 and 2. [Why detours leave the endpoint unchanged](Illustrated/Paper.md#abstract) · [The open uniqueness question beyond these routes](https://maraalexeev.github.io/monster-route-lean/weight-two.html#Preliminaries)

* **[Why should the Monster exist?](https://maraalexeev.github.io/monster-route-lean/research.html)** A guided tour of the strongest arguments, counterexamples and open questions. [GitHub reading copy](Classical/Discoveries.md) · [How large a sign must be](Classical/FirstGap.md)

* **[One missing direction forces 96,256](Classical/AllSizes.md)** A proposed calculation explains when removing one eigenspace forces a sign symmetry. Whether such a choice must exist remains open.

* **[Can multiplication single out a vector?](Classical/FirstDirection.md)** A proposed geometric argument rules out every construction with one free end through 35 junctions. The reason to look at all sizes is that their outputs span exactly the vectors fixed by every symmetry in a positive real table.

* **[Can two vectors reveal the first symmetry?](Classical/FiniteSymmetry.md)** A proposed proof that two vectors generate the primary multiplication table. A counterexample in the full 196,883 dimensions shows why generation and three trace identities still allow a trivial symmetry group modulo 19.

* **[Can arithmetic tensor geometry force a first symmetry?](Classical/TensorGeometry.md)** Two proposed routes from approximate symmetries to exact ones, and a finite test in Moonshine that produced 56 plausible vectors. The full spectrum ruled out all 56 for the proposed order-three construction.

* **[Where could the first symmetry come from?](https://maraalexeev.github.io/monster-route-lean/symmetry.html)** This guide covers the search for an initial symmetry. Two dimension bounds would force rigidity. One stationary point of the right kind would suffice for Moonshine. What connects the two? The [GitHub reading copy](Classical/FirstSymmetry.md) includes the argument in 783 dimensions, counterexamples, and questions for reviewers. These proposals await human review.

* **[What forces the extra symmetry?](Classical/WhatForcesTheProducts.md)** Erase the products between three pieces of Moonshine. Given the common algebra and its actions, traces of three multiplications would recover those products up to a single sign. The [one-line sign change](Classical/Notes/ThirdTrace.md#5-why-the-second-traces-alone-fail) shows why two multiplications are insufficient. This classical proposal and the other new results await human review.

* **[From a multiplication triangle to Moonshine](Classical/AxisMoments/TriangleToMoonshine.md)** The original test looks for two vectors with specified products. A [later argument](Classical/AxisMoments/TwoCharges.md) needs just one stationary point of either of two charges. Its existence is open.

* **[What physics suggests about the Monster](Classical/PhysicsTests.md)** A triangle in the Leech lattice explains why a possible maximum is a saddle and recovers a direction from the three-state Potts model. The [order-three argument](Classical/Notes/DefectTest.md) asks how little symmetry would suffice to force Moonshine.

* **[Research plan · Why should the Monster arise?](Classical/ResearchPlan.md)** The open problem is to explain why the multiplication should force so many symmetries. Two small examples show why [invertible products](Classical/Notes/PairingControl.md) and [apparently stable polynomial ranks](Classical/AxisMoments/RankTest.md) can mislead us.

* **[Where the extra symmetries come from](Classical/GeometryAndSymmetry.md)** explains one rotation in Moonshine and asks whether a competing theory could give different partition functions. See the proposed comparisons [through genus 18](Classical/Notes/Genus18.md) and [in genus 19](Classical/Notes/Genus19Proof.md). These classical drafts include reproducible numerical checks and questions for human reviewers.

* **[Can multiplication force an Ising axis?](Classical/AxisMoments/README.md)** A [quadratic test](Classical/AxisMoments/Quadratic.md) would force two perpendicular axes if squared length can be recovered from projections onto real axes. A [counting argument](Classical/AxisMoments/Count.md) would also suffice if enough axes exist. The [review and equations](Classical/AxisMoments/Certificates.md) explain what remains open.

* **Why does the Monster exist?** Start with the [one-minute guide for reviewers](Classical/ForReview.md). [The first return](Classical/Notes/HairFirstReturn.md) proposes a way to recover generators and relations from the first excited level. The [classical index](Classical/README.md) collects the investigations. [Download current sources (ZIP)](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip). These investigations are separate from the Lean theorem below. The [Carpi–Codogni review draft](CarpiCodogni/README.md) concerns the partition function subalgebra.

* The [illustrated paper](Illustrated/Paper.md) gives the proof, [alternative approaches](Illustrated/Paper.md#alternatives) and [further questions](Illustrated/Paper.md#connections). Try the [circle rotation experiment](https://maraalexeev.github.io/monster-route-lean/#circle-turns) and explore the six interactive figures. For offline reading, save the [HTML file](docs/index.html) using **Download raw file** and open it in a browser.
* The [mathematical companion](Companion.md) develops the Leech geometry, the calculations with twisted modules and the earlier attempts at recognition. The [short proof](PaperProof.md) is a more compact reference.
* The [original question](Question.md) and [review of the formulation](Review.md) explain the choices behind the theorem. Uniqueness here concerns the specified paths. The general uniqueness conjecture for Moonshine lies outside the result.

<a id="what-still-needs-proof"></a>
<a id="scope-and-alternative-proofs"></a>

## Check the proof

Lean checked the [main theorem](QuietChecks/MonsterGoal.lean) and the [passage theorem](QuietChecks/Passage.lean), which identifies every stop after the last departure from Leech. The [compiler reports](QuietChecks/monster-verification.txt) give the precise statements and axiom dependencies. The paper also gives results beyond these declarations, including the [minimum product of orders](Illustrated/Paper.md#product-cost) and the [five rooted Niemeier lattices that attain the bound](Illustrated/Paper.md#niemeier). The latter argument grew out of a second AI review. A [small Python check](Illustrated/Source/check_niemeier.py) covers the arithmetic.

The [proof release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1) includes the project sources and a checksum. The [replay guide](QuietChecks/Replay.md) explains the external libraries and the difference between reconstructing the sources and checking the proofs. The original Lean run was incremental. A complete independent rebuild and human review remain unconfirmed.

<a id="reproduce"></a>
<a id="the-mathematical-question"></a>

[Source for the illustrated editions](Illustrated/Source/README.md) · [Verification history](Companion.md#reproduce)

## Licenses

The original Lean proofs and software use the [Apache License 2.0](LICENSE). The paper, documentation and illustrations use [Creative Commons Attribution 4.0](LICENSE-CONTENT.txt). Third-party terms and credits are preserved. See [scope and suggested attribution](LICENSING.md).

## Acknowledgments

This project builds on [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. LeanVOA supplies the Moonshine construction, Zhu modularity and the finite automorphism theorem used here. The argument for opposite charges also builds on [LeanVOA’s rank-one lattice reconstruction](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/LatticeReconstruction.lean). The adapted root-space, weight-enumerator, charge-recursion and integral-spectrum arguments carry their original notices and [license](VOAProof/LeanVOA-LICENSE.txt).

## Agent acknowledgment

Mara Alexeev posed the question. OpenAI Codex agents using GPT-6.2 Astra developed arguments, wrote and checked Lean proofs, reviewed the work and prepared the exposition. The first question was recorded on 7 December 2026 at 21:24:21 EST. Lean checked the main theorem on 9 December at 01:58:31 EST (UTC−5), **28 hours, 34 minutes and 10 seconds** later, including pauses. The [full acknowledgments and timeline](Companion.md#agent-acknowledgment) distinguish this milestone from later work.
