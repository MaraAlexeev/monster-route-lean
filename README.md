# The route to the Monster

*In memory of John Horton Conway.*

**[Read the interactive paper](https://maraalexeev.github.io/monster-route-lean/)** · **[Research guide](https://maraalexeev.github.io/monster-route-lean/research.html)** · [GitHub edition](Illustrated/Paper.md) · [Works cited](Illustrated/Paper.md#works-cited) · [Download the interactive edition](https://github.com/MaraAlexeev/monster-route-lean/raw/refs/heads/main/docs/index.html) · [Download the Lean proof (ZIP)](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip)

## TLDR for experts

**[The route theorem](Illustrated/Paper.md#statements).** Starting with three copies of $V_{E_8}$, every sequence of [allowed cyclic orbifolds](Illustrated/Paper.md#rule) that ends with finite symmetry leads to Moonshine and its full group, the Monster. The shortest route takes two steps through the Leech lattice theory. [Lean verifies the specified family](Illustrated/Paper.md#verification). Unrestricted Moonshine uniqueness remains open.

**[Can we draw the Monster?](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#main-findings)** Mark 0, 1, 3 and 9 on a circle of thirteen points. Their six gaps give the projective plane of order three. In the [smallest drawing that distinguishes straight paths from turns](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#antipode), twelve paths meet at one opposite point. This gives a relation for the Bimonster.

**[Why 196,882?](Classical/Calculations/Plane/SETDimension/README.md)** Give the thirteen points and thirteen lines switches satisfying the incidence rules. Require the four returns at each point to agree. A proposed computer-assisted proof gives the sharp minimum over the field of three elements, starting from these relations alone. A nontrivial action of the even words requires 196,882 dimensions, and a full action with distinct switches requires 393,764. [The proof and the extra two dimensions](Classical/Calculations/Plane/SETDimension/Sharp.md) · [What remains open](Classical/Calculations/Plane/SETDimension/Research.md)

**[One edge decides the signs](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-edge).** For one Monster, fix the specified ternary representation, rotation and bit operations. The proposed proof recovers all 52 star operations from the point and line equations and three initial commutations. The key contradiction is visible on a cube. A move would connect two directions with opposite signs under a star that commutes with it. [What remains open](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#proposed-research-plan) · [Other arguments and counterexamples](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/FurtherReading.md)

*Thirteen-point summary · AI-generated · Original model unverified · Created 2026-12-15 · Last updated 2026-12-17 by GPT-6.3 Astra*

[One SET and 468 loops](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop) · [Try the two moves](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [All 24 classical papers](https://maraalexeev.github.io/monster-route-lean/papers.html)

<!-- end expert summary -->

**[Why weight two?](https://maraalexeev.github.io/monster-route-lean/weight-two.html)** A shortest line in the Leech lattice supplies two states of the same energy. Together they determine Moonshine. The [genus-14 calculation](Classical/WeightTwo/README.md) separates the 71 standard examples. Whether these exhaust the possibilities remains open. [Earlier tests and counterexamples](Classical/Tests/README.md)

**Continuing this research?** [Start with the research handoff](ResearchStatus.md) for results, counterexamples and the first open step in each approach. The [mathematics and physics survey](Classical/ResearchConnections.md) gives thirteen research questions, with sources and tests. The [circle and symmetry argument](Classical/CircleAndMonster.md) is a separate classical proposal for review.

## One SET and 468 loops

[![Remove the three solid cards. The six surviving cards and their rows and columns form one twelve-switch loop.](Classical/Papers/figures/set-loop.svg)](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop)

**[Trace the loop, swap the beads and color the seven dots](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#set-loop).** Remove cards 1, 5 and 9. The six that remain give a twelve-switch loop. In the specified ternary model, two crayons explain how 4,692 exact checks cover 196,884 basis vectors. A switch exchanges the copies, and three verified symmetries carry the result to all 468 loops.

The identification of the Bimonster and its Monster factor uses the Conway–Simons theorem. Why the geometry should force the matrix rules remains open.

[Matrix proof](Classical/Calculations/Plane/SetLoop/Proof.md) · [Monster factor](Classical/Calculations/Plane/SetLoop/Clock.md) · [Reproduce the checks](Classical/Calculations/Plane/SetLoop/README.md#reproduce-the-result)

*SET section and drawing · AI-generated by GPT-6.3 Astra · Created 2026-12-17 · Last updated 2026-12-17*

## Read the mathematics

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
