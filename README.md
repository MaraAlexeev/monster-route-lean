# The route to the Monster

*In memory of John Horton Conway.*

**[Read the interactive paper](https://maraalexeev.github.io/monster-route-lean/)** · **[Research guide](https://maraalexeev.github.io/monster-route-lean/research.html)** · [GitHub edition](Illustrated/Paper.md) · [Works cited](Illustrated/Paper.md#works-cited) · [Download the interactive edition](https://github.com/MaraAlexeev/monster-route-lean/raw/refs/heads/main/docs/index.html) · [Download the Lean proof (ZIP)](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip)

## TLDR for experts

**[The route theorem](Illustrated/Paper.md#statements) · [Lean verification](Illustrated/Paper.md#verification)**

Start with three copies of $V_{E_8}$ and take any sequence of [allowed cyclic orbifolds](Illustrated/Paper.md#rule). If the final symmetry group is finite, the endpoint is Moonshine and its group is the Monster.

**[Twenty-four classical papers for review](https://maraalexeev.github.io/monster-route-lean/papers.html) · 15 December**

**[Two moves from thirteen points](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html).** Can we [close a triangle without adding a coordinate](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle)? Our proposed proof shows that this minimum forces characteristic three and Soicher’s relation. Then [two paths](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#two-frames) share 24 operations. With one more coordinate they can share just four. [Conway’s Y](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [The spider](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#from-frames-to-spider) · [Matrix recovery](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/LineRigidity.md) · [Calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html)

**[Three sign changes and the order of the Monster](https://maraalexeev.github.io/monster-route-lean/crayon.html).** How does adding one symmetry help make the group simple? Starting with the established matrix action, two small certificates recover the orbit counts for the order. [Check the calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Finite/README.md)

**[Thirteen points and fifteen primes](https://maraalexeev.github.io/monster-route-lean/thirteen.html).** A marked elliptic curve labels the projective plane used for two explicit generators. A separate arithmetic recipe reproduces the entire order. Why this marking detects all fifteen primes remains open.

**[What can weight six distinguish?](https://maraalexeev.github.io/monster-route-lean/through-six.html)** The proposed comparison shows that every positive solution of the four ordered trace laws passes the reconstruction tests through weight eight. Uniqueness of the input geometry remains open.

**[Why 196,883?](https://maraalexeev.github.io/monster-route-lean/capacity.html)** In a positive real vertex operator algebra of central charge 24 with no weight-one states, we propose a sharp bound of 196,883 primary states of weight two. Equality gives all four ordered trace laws. [Four Casimirs](https://maraalexeev.github.io/monster-route-lean/four-casimirs.html) derives holomorphicity directly at equality. The remaining question is Moonshine uniqueness in this positive class.

**[The Monster as a projective symmetry group](https://maraalexeev.github.io/monster-route-lean/quadrics.html).** Map each weight-two direction to its square in a finite quotient. The proposed reconstruction recovers the original product from the embedded image. Moonshine gives the Monster. Must every equality case give the same image up to projective equivalence? [Checks and failed approaches](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Extremal/README.md)

**[Testing one table](https://maraalexeev.github.io/monster-route-lean/recursion.html).** At equality a prescribed product has at most one positive extension. The [positivity test](https://maraalexeev.github.io/monster-route-lean/positivity.html) stops at weight six. The consistency tests continue at every weight. A [Jacobi calculation](https://maraalexeev.github.io/monster-route-lean/jacobi.html) restricts infinitesimal changes. If two systems of quadrics can be made to agree after omitting at most 650 dimensions on each side, [the theories are isomorphic](https://maraalexeev.github.io/monster-route-lean/separation.html). We have no proof that such an overlap must occur.

**[A global maximum cannot have exactly three interior energies](https://maraalexeev.github.io/monster-route-lean/three-energies.html).** Under the four trace laws, three levels at a maximum would force the Potts spectrum. [Its products give a larger value](https://maraalexeev.github.io/monster-route-lean/potts.html), a perpendicular pair of axes and three independent commuting rotations of order three. The remaining case has four or more levels. These are classical proof proposals for review.

**[Two energies and 496 axes](https://maraalexeev.github.io/monster-route-lean/two-energies.html).** Under four mixed trace laws, finding a split with just two shared energy levels is equivalent to finding an Ising axis. One case gives 31 frames of 16 axes. Must such a split exist?

**[Genus twenty](https://maraalexeev.github.io/monster-route-lean/genus-20.html).** The proposed vanishing argument reduces the comparison to a ten-branch condition and covering pencils. The K3 surface argument needs expert review.

**[Higher energy states](https://maraalexeev.github.io/monster-route-lean/primary-actions.html)** · **[A global bound on the cubic](https://maraalexeev.github.io/monster-route-lean/global-maximum.html)** · **[Twenty-four directions](https://maraalexeev.github.io/monster-route-lean/frames.html)**

[Optimal paths](https://maraalexeev.github.io/monster-route-lean/antipodal.html) · [Commuting operators](https://maraalexeev.github.io/monster-route-lean/commuting.html) · [Singular squares](https://maraalexeev.github.io/monster-route-lean/singular-squares.html) · [Commutator bound](https://maraalexeev.github.io/monster-route-lean/commutator-bound.html) · [Tricritical to Ising](https://maraalexeev.github.io/monster-route-lean/tricritical.html)

**Earlier results** · [120° rotation](https://maraalexeev.github.io/monster-route-lean/research.html#a-rotation-in-two-coordinates) · [Reconstruction](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [96,256 missing directions](https://maraalexeev.github.io/monster-route-lean/research.html#one-missing-direction) · [Carpi–Codogni](https://github.com/MaraAlexeev/monster-route-lean/blob/main/CarpiCodogni/README.md)

<!-- end expert summary -->

**[Why weight two?](https://maraalexeev.github.io/monster-route-lean/weight-two.html)** A shortest line in the Leech lattice supplies two states of the same energy. Together they determine Moonshine. The [genus-14 calculation](Classical/WeightTwo/README.md) separates the 71 standard examples. Whether these exhaust the possibilities remains open. [Earlier tests and counterexamples](Classical/Tests/README.md)

**Continuing this research?** [Start with the research handoff](ResearchStatus.md) for results, counterexamples and the first open step in each approach. The [mathematics and physics survey](Classical/ResearchConnections.md) gives thirteen research questions, with sources and tests. The [circle and symmetry argument](Classical/CircleAndMonster.md) is a separate classical proposal for review.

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
