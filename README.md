# The route to the Monster

*In memory of John Horton Conway.*

**[Explore the drawings](https://maraalexeev.github.io/monster-route-lean/)** · [Next research question](Classical/Calculations/Plane/TwoHexagons/NextStep.md) · [Proof guide](Classical/Calculations/Plane/TwoHexagons/Guide.md) · [Reading list](ReadingList.md) · [Illustrated paper](https://maraalexeev.github.io/monster-route-lean/route.html) · [Lean release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1)

Can a drawing small enough to fit on one sheet explain why the largest sporadic simple group exists? We want to compute with the drawing, see why the group is finite and simple, and count its elements.

## TLDR for experts

**[Eighteen switches](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/TwoHexagons/Guide.md).** Two lines, six points on them, nine joins and one extra point give a presentation whose even subgroup is the Monster by [a change of generators and Ivanov’s theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/TwoHexagons/Completion.md). The proposed direct proof separates a matrix witness for noncollapse from the arguments for finiteness, simplicity and order. It is computer-assisted and awaits independent review.

**[The geometric question](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/TwoHexagons/NextStep.md).** Can we replace that witness by a construction on twelve letters? In the proposed geometry a tetrahedron gives 200 prescribed drawings of a cube. The same diagonals occur in all of them. We still need to force the diagonals and construct the underlying graph.

**[The route theorem](Illustrated/Paper.md#statements).** Starting with three copies of $V_{E_8}$, every sequence of [allowed cyclic orbifolds](Illustrated/Paper.md#rule) ending with finite symmetry leads to Moonshine and the Monster. [Lean checked this specified family](Illustrated/Paper.md#verification). The general Moonshine uniqueness question remains open.

*Research summary · Original AI model unverified · Created 2026-12-15 · Revised 2026-12-17 by GPT-6.3 Astra and 2026-12-18 by GPT-6 (variant unverified) · Last updated 2026-12-21 by GPT-6.3 Astra*

<!-- end expert summary -->

## Can a triangle replace the matrix example?

[![Move one letter at each corner around a triangle. Four choices at each of three corners, in two directions, give 128 arrangements.](Classical/Calculations/Plane/TwoHexagons/Cycle.svg)](Classical/Calculations/Plane/TwoHexagons/ThreeRecords.md)

[All 128 neighborhoods fit](Classical/Calculations/Plane/TwoHexagons/Spokes.md). Two routes then [force a pair of names to represent one vertex](Classical/Calculations/Plane/TwoHexagons/FiveCuts.md). The simplest repair we found uses a triangle. Give each arrangement a twin, then [break up one triple out of four](Classical/Calculations/Plane/TwoHexagons/ThreeRecords.md#one-rule-across-all-the-spokes) to keep the same names throughout the drawings at one anchor. The rule preserves [all 24,127,488 table edges](Classical/Calculations/Plane/TwoHexagons/FourEnds.md).

**[Turn the two drawings in opposite directions](Classical/Calculations/Plane/TwoHexagons/ReverseTurn.md).** With the first 128 centers placed, each new center has 336 neighbors already drawn. Two different centers can share at most 36. That forces where each center goes. The revised construction adds 74,880 exterior spokes around one choice of vertex. The [next question](Classical/Calculations/Plane/TwoHexagons/NextStep.md#what-to-try-next) is whether every route to the same vertex gives it the same name.

[Illustrated argument](https://maraalexeev.github.io/monster-route-lean/#table-edges) · [Verification transcript](Classical/Calculations/Plane/TwoHexagons/edge-checks.txt) · [Earlier question about two walks](Classical/Calculations/Plane/TwoHexagons/OneCorner.md#the-drawing-to-try)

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

*README · Original AI variant unverified · Created 2026-12-07 · Last updated 2026-12-21 by GPT-6.3 Astra. New guide and GitHub About text generated by GPT-6.3 Astra on 2026-12-21. [Earlier research summaries and their credits](ReadingList.md).*

Mara Alexeev posed the question. OpenAI Codex agents using GPT-6.2 Astra developed arguments, wrote and checked Lean proofs, reviewed the work and prepared the exposition. The first question was recorded on 7 December 2026 at 21:24:21 EST. Lean checked the main theorem on 9 December at 01:58:31 EST (UTC−5), **28 hours, 34 minutes and 10 seconds** later, including pauses. The [full acknowledgments and timeline](Companion.md#agent-acknowledgment) distinguish this milestone from later work.
