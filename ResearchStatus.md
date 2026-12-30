# Continuing the Monster investigation

**Current question · 29 December 2026**

[Draw the eighteen switches](Classical/Calculations/Plane/TwoHexagons/Guide.md#draw-the-group) · [Current research plan](Classical/Calculations/Plane/TwoHexagons/NextStep.md) · [Reading list by topic](ReadingList.md) · [Illustrated guide](https://maraalexeev.github.io/monster-route-lean/)

The immediate goal is a geometric witness that two switches act differently. The group already has a [matrix witness](Classical/Calculations/Plane/TwoHexagons/Switches.md). Reproducing that calculation checks the presentation. To replace it, we need a construction that starts independently of the Monster.

**New starting point.** The [full-space argument](Classical/Calculations/Plane/TwoHexagons/FullSwitches/README.md) absorbs the 56-sign ambiguity by conjugation. The [two-return theorem](Classical/Calculations/Plane/TwoHexagons/FullSwitches/TwoTests.md) determines a third-turn up to a half-turn in the specified signed tensor model. The proof checks a whole family of triangles per return. It has [an angle-only alternative](Classical/Calculations/Plane/TwoHexagons/FullSwitches/Angles.md). These are proposed proofs, with the finite checks linked in each note.

**Two marks per direction.** Begin at [the new overview](Classical/Calculations/Plane/TwoHexagons/TwoMarks/README.md). Ordinary returns admit two explicit models. The extra comparison with the turned switch distinguishes them on an even triangle. A direct hand count gives [an inner product of −1](Classical/Calculations/Plane/TwoHexagons/TwoMarks/MinusOne.md) for positive transport. The extra assumption and the remaining ambiguity both matter.

**Next experiment.** Derive the 24-dimensional action on the multiplicities from the geometry. [One exchange](Classical/Calculations/Plane/TwoHexagons/FullSwitches/HalfTurn.md) forces the commutator law under a condition on the invisible switches. It leaves 24 dimensions for each of 4,096 sign patterns. [Rotating just two positions](Classical/Calculations/Plane/TwoHexagons/FullSwitches/Strong.md) preserves the action on switch labels and every mirror reversal, but produces an infinite-order word. Any new condition should rule that example out before attempting the eighteen relations.

**Previous starting point.** [One extra mark](Classical/Calculations/Plane/TwoHexagons/OneMark.md) supplies 256 positions on an octad. The [triangle argument](Classical/Calculations/Plane/TwoHexagons/ThirdSide.md) and [return condition](Classical/Calculations/Plane/TwoHexagons/OneReturn.md) give a rotation on 49,428 dimensions. The open question concerns the three remaining spaces of 49,152 dimensions. [Compare two routes to one odd ray](Classical/Calculations/Plane/TwoHexagons/NextStep.md#the-next-overlap). A single four-pair overlap admits 976 sign lists but only 16 switch restrictions. A counterexample would need to survive the simultaneous comparisons.

**The board and the dodecahedron.** [Six beads from a dodecahedron](Classical/Calculations/Plane/TwoHexagons/SixFaces.md) derives a hexagon and the end-color increment from the five cubes. The [tensor calculation](Classical/Calculations/Plane/TwoHexagons/BoardRoutes.md) explains why three ways of matching colors give all three possible answers. The physical cube rotation cannot implement this increment. It fixes the constant coloring and cycles the face pairs in two triples.

**One rule for all ten pairs.** The [four-edge rule](Classical/Calculations/Plane/TwoHexagons/CubicLift.md) works simultaneously on 2,184 positions and is unique for the prescribed base, axes and last switch. The [local group](Classical/Calculations/Plane/TwoHexagons/Derivative.md) has order 20,056,328,248,320. The next switch fails by fixed points. Even mixing two different games fails after fixing a spectator turn. Seek a different orbit with the opposite discrepancy on that restricted set.

**The complex candidate is ruled out.** The [sign obstruction](Classical/Calculations/Plane/TwoHexagons/BeadSignTest.md) rejected the first module. The replacement passes [891 local comparisons](Classical/Calculations/Plane/TwoHexagons/TwoTriangles.md), but [two order-three moves](Classical/Calculations/Plane/TwoHexagons/BeadObstruction.md) have impossible traces. Do not seek changes of basis for the published bead multiplicities. Test alternative actions of the cycle on the equal types against all the classes outside the shared subgroup before any attempt to identify the red switch. The geometric orientation rule and the separate finite-field matrix example are unaffected.

**One comparison between two finite groups.** Begin with [six beads](Classical/Calculations/Plane/TwoHexagons/SixBeads.md). Check the graph reconstruction on [three squares](Classical/Calculations/Plane/TwoHexagons/CubeGraph.md) and the [364-point calculation](Classical/Calculations/Plane/TwoHexagons/Triple.md). A common action needs the end change and second swap to commute. Direct identification of the 81-state slices fails by fixed points. Even using disjoint unions of projective points of any norm cannot repair this. The [reduction](Classical/Calculations/Plane/TwoHexagons/SixBeads.md#one-remaining-commutation) presents the target but does not prove the factors survive.

**A local rule from the five solids.** [Five drawings of one turn](Classical/Calculations/Plane/TwoHexagons/FiveSolids.md) derives a common element of exponent dividing three by adding three translations. With the binary group embedded and both braids, the seven independent turns generate a group of order 2,187. The [change of three slots](Classical/Calculations/Plane/TwoHexagons/FiveSolids.md#exactly-what-survives-a-change-of-cubes) leaves exactly two common directions. Check the transport of the parallel mirrors and try to realize a closed walk directly on these overlapping subgroups. The common element differs from the color shift below.

**Shorter order proof.** [One path and 255 partners](Classical/Calculations/Plane/TwoHexagons/OneIn256.md) gives a new route from the first eight positions to the full order and the ninth orbit. [Replay the arithmetic](Classical/Calculations/Plane/TwoHexagons/one_in_256.py). For review, check the reverse path construction and the use of averages before transitivity. This removes a geometric count from the order argument. It still assumes the nonabelian witness.

| Use this result | What it leaves open |
| --- | --- |
| [Ten square returns](Classical/Calculations/Plane/TwoHexagons/TenSquares.md) recognize the table graph. [Labels return automatically](Classical/Calculations/Plane/TwoHexagons/ReturnLabels.md). | Must the walks close at all? A component considered by itself can pass nine tests and fail the tenth. |
| [The same diagonal pattern occurs in 200 drawings](Classical/Calculations/Plane/TwoHexagons/OppositeCorners.md). | Which diagonals are present? Try [the two orders of a seven-step walk](Classical/Calculations/Plane/TwoHexagons/OneCorner.md#the-drawing-to-try). |
| [A matching of two layers](Classical/Calculations/Plane/TwoHexagons/EdgesAsDots.md) gives the required exchanges under explicit hypotheses. | Construct a simple graph meeting those hypotheses. [Parallel edges](Classical/Calculations/Plane/TwoHexagons/ParallelEdges.md) change the problem. |
| [One extra bit](Classical/Calculations/Plane/TwoHexagons/OneBit.md) defeats the seven-step comparison in the abstract switch action. | Seek an argument using actual vertices. Longer braid words alone cannot fix this. |
| [The missing octahedron](Classical/Calculations/Plane/TwoHexagons/EdgePatch.md) supplies 24,336,385 core links. [Four swaps](Classical/Calculations/Plane/TwoHexagons/FourSwaps.md) and [two copies](Classical/Calculations/Plane/TwoHexagons/TwoCopies.md) complete 33 more around one cube. | Test simultaneous extensions for cubes sharing an edge. |
| [Six pairs and five rounds](Classical/Calculations/Plane/TwoHexagons/SixPairs.md) repairs the diagonal overlaps. [One triangular face](Classical/Calculations/Plane/TwoHexagons/ThreeIntermediates.md) forces all 54 labels under additional hypotheses. | [All 128 neighborhoods fit](Classical/Calculations/Plane/TwoHexagons/Spokes.md). The [exterior extension](Classical/Calculations/Plane/TwoHexagons/OutsideSpokes.md) uses the original support sizes. |
| [Five cuts determine a comparison](Classical/Calculations/Plane/TwoHexagons/FiveCuts.md). Two routes force two distinct records to carry a common name. [Three fours and four triples](Classical/Calculations/Plane/TwoHexagons/ThreeRecords.md) resolve the local conflicts across all spokes at one anchor. | [All table edges pass](Classical/Calculations/Plane/TwoHexagons/FourEnds.md). One cube can also be preserved as a separate extension. |
| [Opposite turns](Classical/Calculations/Plane/TwoHexagons/ReverseTurn.md) give 384 common spokes. The [coset construction](Classical/Calculations/Plane/TwoHexagons/Anchor/Records.md) settles all 29,184 intermediate spokes simultaneously. | The [full neighborhood](Classical/Calculations/Plane/TwoHexagons/Anchor/README.md) works for a fixed anchor. Construct a change of anchor. |
| [The new switch must move the rotation](Classical/Calculations/Plane/TwoHexagons/Anchor/Directions.md) if the colored relations survive. There must be a distinct third subgroup for each table. | Can the first two rotations commute? [The next test](Classical/Calculations/Plane/TwoHexagons/NextStep.md#what-to-try-next) asks for a construction or a contradiction. |
| [Bounds on a smaller witness](Classical/Calculations/Plane/TwoHexagons/Witness/README.md). With the earlier graph results the minimum in characteristic zero is 196,883, and a permutation action needs at least 842,609,327 points. | Find a short rule for an action or a direct argument for noncollapse. Neither bound proves existence. |

A counterexample to the universal walk claim would leave the construction of a single example worthwhile. Keep these problems separate. [Replay the small checks](Classical/Calculations/Plane/TwoHexagons/NextStep.md#reproduce-the-small-checks) before enlarging a search.

*Opening handoff · AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Updated 2026-12-21 by GPT-6.3 Astra · Last updated 2026-12-29 by GPT-6.3 Astra*

## Earlier work on multiplication, physics and geometry

**Research handoff for people and agents · 15 December 2026**

[Mathematics and physics survey](Classical/ResearchConnections.md) · [Current source ZIP](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) · [Classical index](Classical/README.md) · [Technical notes](Classical/Notes/README.md)

**What simple conditions, motivated independently of the Monster, force a theory with this much symmetry?** We want to explain why the extra symmetries preserve multiplication and why a theory should have the structure that makes them possible.

## Can the finite action itself be specified simply?

[Three sign changes](Classical/Papers/Crayon.md) explains the inversion argument for simplicity. [The group check](Classical/Calculations/Finite/Action.md) recovers the two orbit counts using the existing matrix construction. [Thirteen points](Classical/Papers/TwoMoves.md) gives a separate arithmetic recipe for every prime exponent and a marked point-line experiment. No construction of the Monster directly from a curve is established.

[Two moves from thirteen points](Classical/Papers/Flag.md) now constructs the ternary matrices from the marked incidence plane and explicit rules. The [one-page specification](Classical/Calculations/Plane/RuleCard.md) uses ideas from Norton, Conway and Seysen. The calculation of both matrices, all fifteen prime divisors by witnesses, the local group order and normal generation by a single sign uses no Monster package. The [full basis comparison](Classical/Calculations/Plane/Comparison.md) is separate. The proposed ternary centralizer proof uses the first orbit certificate with external local action and triality facts. It requires further review.

The [one-sign test](Classical/Calculations/Plane/FrameTest.md) and [common basis argument](Classical/Calculations/Plane/CycleFreedom.md) recover all 49,152 singleton cycles up to a change of coordinates, using [the rotation calculation](Classical/Calculations/Plane/Gauge.md). The [older line comparison](Classical/Calculations/Plane/LineRigidity.md) then handles the remaining blocks with the diagonal fixed. The bit action, rotation, local point powers, three star commutations and line relations are given. Try to deduce $z^x\in\widehat Q$ from these and the star product. [Star recovery](Classical/Calculations/Plane/StarRecovery.md) gives a different sufficient assumption. The [labelled Y](Classical/Calculations/Plane/YDiagram.md) relates the presentations.

The [paired-field audit](Classical/Calculations/Plane/OrderAudit.md) tests the 502 transitions simultaneously and obtains the pair stabilizer via two inner products. Its inputs include a common local action and the frame stabilizer rule over both fields. Do not infer this rule from the counts. For the [neighboring triangles question](Classical/Calculations/Plane/TwoLeaves.md), a countermodel with the fourth point absent is known. Keep that point in future tests.

[The two-frame test](Classical/Calculations/Plane/TwoFrames.md) characterizes the Conway–Simons relation by the jump from four to 24 operations common to two paths. [Moving a mark](Classical/Calculations/Plane/FrameTransport.md) gives an independent test with an exact gap. [Ring reflections](Classical/Calculations/Plane/RingReflection.md) supply the exact hypothesis of [the half-turn argument](Classical/Calculations/Plane/SpiderTest.md) for the spider. These notes give a proposed direct derivation without invoking the Bimonster identification. The [four-coordinate argument](Classical/Calculations/Plane/TriangleDimension.md) forces the common operation from a minimal affine realization of one triangle, using Soicher’s propagation theorem. There is also a [direct three-triangle verification](Classical/Calculations/Plane/TriangleCertificate.md) for each ring. A fifth coordinate admits a counterexample. What remains to justify is the minimum itself. [The six-node calculation](Classical/Calculations/Plane/Hexagon.md) explains what a path substitution forces and where it stops. Do not infer deflation from mere finiteness, diagram symmetry, or one successful ring. The two-frame note contains counterexamples and reproduction instructions.

The [five-switch investigation](Classical/Calculations/Plane/README.md#five-switches) gives three local alternatives to minimizing dimension. The simplest asks for a [shortcut across a specific cube](Classical/Calculations/Plane/Cube.md). An arbitrary cube with a shortcut does not suffice. [Completing triples](Classical/Calculations/Plane/CloseTriples.md) or [finding just one pair with at least seven common neighbors](Classical/Calculations/Plane/OnePair.md) forces the 81-position van Lint–Schrijver geometry and detection by the five path switches. [The global argument](Classical/Calculations/Plane/AcrossTriangles.md) also needs weaker tests at the other eleven neighbors of one triangle and uses Soicher’s propagation theorem, or repeats the tests on every triangle. None of the local conditions follows from incidence alone. A useful next step is to motivate one independently or find a construction that supplies it.

**[The common antipode](Classical/Calculations/Plane/Antipode.md)** now gives a stronger result. Use the six actual path coset lists of a triangle. The smallest drawing preserving the full induced two-step neighborhood has 486 vertices. All twelve straight paths from one vertex meet at the opposite point after three steps. That gives the actual fourth power on the one triangle, bypassing the eleven additional tests. The local realization is explicit. The minimization is an extra choice. Requiring straight tracks just to close in six steps fails even on seven switches. [Interchanging steps and diagonals](Classical/Calculations/Plane/Redraw.md) gives a second route to the local cube shortcut.

**Next tasks.** Derive the singleton cycles or give a useful obstruction. Merely asking for all word identities cannot fix the diagonal condition, as the [quotient example](Classical/Calculations/Plane/PairGram.md) shows. Reversing it passes the thirteen power tests and fails signed transport. Audit the [moment and 506-entry argument](Classical/Calculations/Plane/Centralizer3.md) without assuming a centralizer theorem. To compute the full order from the same model, derive the partner count directly in characteristic three or prove a compatible lift. Avoid searching for another generating pair unless it reduces the dependencies. Changing the marked line still breaks the three-exponent pattern.

## Can two geometries pass the full tests? · 15 December

[Reconstruction](Classical/Papers/Recursion.md) gives at most one positive extension per fixed metric table and reduces existence to successive finite linear algebra tests. The Gram calculation and the identity at indices $(0,-2)$ force the rest of the commutators. [Positivity](Classical/Papers/Positivity.md) shows why the signs need only be checked through grade six. No explicit last grade is known for the other tests.

[Jacobi](Classical/Papers/Jacobi.md) identifies all cubic Lie relations and gives an upper bound on first-order motions preserving the kernel dimension. This does not rule out isolated alternatives. [Separation](Classical/Papers/Separation.md) treats distinct solutions. Agreement of all but 650 dimensions of the full systems of quadrics, after any complex change of variables, implies isometry.

**What is automatic?** The [calculation through weight five](Classical/Papers/ThroughFive.md) transfers the Gram and zero-mode tests from Moonshine to any positive solution of the four laws. It is a classical proposal. [The mixed pair identity](Classical/Calculations/Extremal/Cross156.md) holds between the two different skew blocks. The same substitution on the large block alone fails. [Independent grade-four calculation](Classical/Calculations/Extremal/FourthTest.md) · [Exact checks](Classical/Calculations/Extremal/README.md)

**Beyond weight five.** The [comparison for three tensor factors](Classical/Papers/ThroughSix.md) proposes that all four-law tables pass the recursion through eight. The Gram matrix at six, including two successive exceptional blocks, is copied in full. The restriction at seven suffices because the smaller span is already known. At eight no sign claim is made.

**Next test.** The first unresolved reconstruction step is weight nine. To repeat the argument one needs $V_8=TV_7+B[-3]V_5$. The smaller span with mode $-2$ at weight eight does not imply this. Find a direct proof or isolate an obstruction before expanding the much larger space of four-factor maps.

## Does attaining the bound force the Monster? · 15 December

[Four Casimirs](Classical/Papers/FourModes.md) gives a proposed proof of regularity and holomorphicity directly from equality. In the positive class the problem is equivalent to Moonshine uniqueness. [Projective reconstruction](Classical/Papers/Quadrics.md) recovers the Griess algebra from the ungraded commutative algebra of the finite quotient, or separately from its two-step Lie quotient. Thus equivalence of the embedded images with the Moonshine model suffices. Existence of such an equivalence is open.

**Controls.** Nearby balanced projections can have trivial projective symmetry. Their degree and dimension do not characterize Moonshine. At [weight six](Classical/Calculations/Extremal/Higher.md) the first spectral split of the weight-twelve primary recovers a pair space already present. The same operator mixes primaries and descendants at weight seven. A proposed symmetry acting scalarly on every weight-two primary is trivial. Further progress needs a constraint on the simultaneous occurrence of the symmetric and alternating pair spaces, or a new construction of a specific nonidentity transformation.

## Why 196,883? · 15 December

[The proposed dimension bound](Classical/Papers/Capacity.md) starts with a positive real vertex operator algebra of CFT type, central charge 24 and no weight-one states. It derives the four ordered trace identities **if the upper bound is attained**. The [equality calculation](Classical/Calculations/Extremal/Equality.md) gives vacuum Casimirs through weight eleven, a nonzero primary remainder at twelve and, with the Tuite–Van character equation, the character and generation. No uniqueness or proof of a first symmetry follows here.

[The three attempted routes](Classical/Calculations/Extremal/README.md) give specific counterexamples to weakened tests, including a spurious commuting direction after dropping the unit. A fourth trace violation in a table passing the first three now requires a negative eigenvalue in one of [two explicit forms](Classical/Calculations/Extremal/Cubic.md). The weight-twelve remainder acts as a scalar on weight-two primaries. See the subsequent higher-weight test above. Keep the assumptions on finite tables distinct from those on positive vertex algebras.

## The first symmetry and the geometry comparison · 15 December

[Research papers](Classical/Papers/README.md) · [Calculations and counterexamples](Classical/Calculations/README.md) · [What to verify](Classical/Papers/Review.md)

**Start with [Two energies, Corollary 8](Classical/Papers/TwoEnergies.md).** In the four-law setting a split with exactly two interior energies exists if and only if a charge-half axis exists, equivalently $M=4$ for the full cubic maximum. A charge-eight split alone does not suffice. At a maximum the remaining energies are at most one by the Hessian bound. Therefore a two-level split at the maximum must be the charge-half case.

**The three-level case.** [The classification](Classical/Papers/ThreeEnergies.md) and [the construction](Classical/Papers/PottsFromTraces.md) together propose that it suffices to find any stress with one direction of energy two and at most three intermediate levels. Three levels force the Potts spectrum. Its products give a larger cubic value, at least 4,861,405,836 charge-half axes, a perpendicular pair and a group of order 27. The papers include the hypotheses, [independent AI checks](Classical/Calculations/Three/Review.md) and the distinction from the formal route theorem. Human review remains open.

**The next obstruction.** Any counterexample to $M=4$ must have four or more interior levels at every positive local maximum and satisfy the strict bound on the zero-energy multiplicity of §6 of the classification paper. A [worked example](Classical/Calculations/Three/Control.md) satisfies the scalar tests at the maximizing split and fails a mixed trace. To exclude the remaining cases, use constraints on products between different spaces or compare different stationary points. A bound on the spectrum at one local maximum alone would have to accommodate known examples with 98,283 interior energies.

[The global estimate](Classical/Papers/GlobalMaximum.md) gives $8/M^2<5.178$. Any proposed improvement must constrain the same multiplication across rows. The [higher-weight calculation](Classical/Papers/PhysicalAction.md) identifies which data are already present in an existing theory. The [genus-twenty argument](Classical/Papers/Genus20.md) needs a geometric review of the ten-branch input and pencil coverage. It makes no uniqueness claim.

## One direction and 24 coordinates · 14 December

[Read the argument](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [Assumptions, review targets and checks](Classical/OneDirection/README.md)

For the positive real table and four mixed primary traces, maximize $A(x)=\|x^2-(x^2,x)x\|^2$ over unit vectors. The [path estimate](Classical/Papers/Antipodal.md) now gives a maximum strictly above 0.56. The upper bound is 8. One value at least $8-10^{-9}$ would give [perpendicular peaks](Classical/OneDirection/FirstPair.md), then [all 24 coordinates](Classical/OneDirection/PairRoute.md) directly. The central new dependency is the [gap in stress charges](Classical/OneDirection/Gap.md), using the sign correction and rank arguments. This is a classical proposal for review.

**First open step.** Prove that a direction reaches the sufficient threshold or find another way to obtain the two peaks. The estimate using a band of 10,000 eigenvectors retains terms discarded by the single-eigenvector argument. Demanding a nonzero product component outside every chosen three-dimensional span fails even for perpendicular axes in the reference table. See §§3–5 of the lower bound.

## From six dimensions to the Griess algebra · 14 December

[Read the reconstruction](https://maraalexeev.github.io/monster-route-lean/reconstruction.html) · [Source, reviews and exact checks](Classical/Reconstruction/README.md) · [Three-vector test](Classical/Reconstruction/ThreeVectors.md) · [Five-level test](Classical/Tests/SmallestBlock/README.md)

**Proposed conditional reconstruction.** With a marked even Leech subalgebra, four mixed trace laws on a positive real table determine all products. There are two extensions of the marking, differing by a sign. With just a metric copy of the symmetric matrices of order three, the proposed argument constructs a copy of order 24 and recovers the whole Griess algebra up to isometric isomorphism. The sign and the shortest lines are conclusions. See the exact assumptions in [Recovery](Classical/Reconstruction/Recovery.md) and the [fifth-trace reduction](Classical/Reconstruction/Foundations.md).

**Open step.** Produce one coordinate stress and two compatible unit vectors in its eigenvalue-one space. The last test is sharp. In the standard algebra, changing a vector without changing its square can lower the last product norm from one to zero. [A two-coordinate weighted example](Classical/Reconstruction/SeedReview.md#why-the-same-moment-argument-stops-at-two) explains why repeating the same low-order moment argument can fail. It does not provide a counterexample in an actual algebra. Keep the finite-table question distinct from arguments that use additional vertex operators.

For the parallel test on a proposed spectrum, the missing 82,161 directions are symmetric matrices. They provide no sign on the states by themselves. Check the mixed seventh trace and the two pointwise inequalities before attempting a dimension bound. The new classical arguments await human review.

If you have time for one page, read [Two ways to reach Moonshine](Classical/CircleAndMonster.md). It explains how an elementary phase change in one construction mixes two kinds of states in another. The unresolved physical question is **why a system should favor the proposed energy gap**.

## Two states of energy two · 13 December

[Read the chapter](https://maraalexeev.github.io/monster-route-lean/weight-two.html) · [Proofs, reviews and reproduction](Classical/WeightTwo/README.md) · [Earlier approaches](Classical/Tests/README.md)

In a unitary strongly rational holomorphic VOA of CFT type with $c=24$ and $V_1=0$, look for a real Virasoro vector of charge one whose energy-two space in $V_2$ has dimension at least two. [Two states suffice](Classical/WeightTwo/double-top/Preliminaries.md). The exchange operator for two copies singles out $V_2$ but leaves this multiplicity open.

* **Algebra.** Can the commuting actions in the [weight-five proof](Classical/WeightTwo/double-top/WeightFiveReferee.md) force a repetition at the endpoint? The proof only gives interior multiplicity when one side has a weight-three primary. Address the case where both spaces of such primaries vanish.
* **Geometry.** The [genus-14 calculation](Classical/WeightTwo/double-top/Anchor.md) proves independence for 71 examples using weight two alone. A 72nd example is still possible. The [global argument](Classical/WeightTwo/double-top/Global.md) proposes a sufficient upper bound at a much larger genus. Try to bound the specific integral there before attempting the entire span.
* **Controls.** Use the [five-dimensional equality case](Classical/WeightTwo/double-top/Local.md), the [430-parameter family passing the averaged tests](Classical/Tests/BlockTests/array/Family.md) and the [three-sheet example with extra insertions](Classical/Tests/ThreeSheets/collision/Example.md) to test a new claim.

## A sign must reverse at least 96,256 directions · 13 December

[Research guide](Classical/Discoveries.md) · [Proofs and reproducible tests](Classical/FirstGap.md).

* **Existence remains open.** For the positive primary table with the indicated mixed traces, a [single quadratic equation](Classical/Notes/ThirdSolution.md) has two constant solutions. Every other complex symmetric solution would be a real sign projector. The linearization has no kernel. A one-block example has only the two trivial solutions despite vanishing through 16,406 vertices. It violates the fourth trace.
* **Proposed gap.** A [nonidentity sign](Classical/Notes/SignRank.md) reverses exactly 96,256 dimensions and is Ising, or reverses 97,328 to 98,491 with [mean square length below 1/120](Classical/Notes/SignBias.md). At zero mean, integrality leaves 97,740 or 98,304. The [complex search](Classical/Notes/ComplexSearch.md) characterizes Ising inputs without a stationarity assumption. [The second charge-two spectrum](Classical/AxisMoments/ChargeTwo.md) is excluded.
* **Do not repeat the power search.** New [exchange-field calculations](Classical/FirstGap.md#reading-the-geometric-obstruction) exclude the eight proposed stress-difference identities. The [scalar agreement estimate](Classical/Notes/Delay.md) has no specified primary at the output. The all-genus one-point question remains open.

## When a single round of products misses a direction · 13 December

**[Guide and checks](Classical/AllSizes.md).** In a positive primary table with the stated mixed traces, take a unit stationary direction, remove one eigenspace of its multiplication operator and span all products of the remaining vectors. The [proposed dichotomy](Classical/Notes/OneMissing.md) gives either the entire space or exactly 100,627 dimensions. In the second case the [sharp bound and sign argument](Classical/Notes/SharpSign.md) forces an Ising sign, so outputs with one free end lie in that same proper space at every size. The subalgebra search with a scalar action on the complement is equivalent to attaining this bound. Existence is still open.

**Separate question for algebraic geometry.** The [hyperelliptic argument](Classical/Notes/Hyperelliptic.md) proposes vanishing through normal order 17 in every genus. One stress difference identity with exponent between two and nine would suffice for complete vanishing. The [weight-six test](Classical/Notes/OddSix.md) led to the later exclusion above. The [discriminant correction](Classical/Notes/TripleCollision.md) invalidates one stronger estimate.

**Controls.** [Two iterations](Classical/Notes/Saturation.md) detect exact orthogonal symmetries up to sign under the mixed traces. A [pair of positive tables](Classical/Notes/CyclicPair.md) agreeing through 2,236 junctions demonstrates the limitations of the first two traces. They fail the fourth. The [reference calculation](Classical/AxisMoments/Closure.md) leaves two span tests and ten-index transfer open. These are classical proposals for review.

## The first symmetry and one marked point · 13 December

**[Can multiplication single out a vector?](Classical/FirstDirection.md)** Over a positive real metric a nonidentity orthogonal symmetry exists exactly when the vectors obtained by contracting copies of the multiplication tensor with one free end fail to span the primary space. This uses [Regts's theorem](Classical/Notes/OneEnd.md#1-an-exact-test-for-the-first-symmetry). Finite vanishing alone leaves the question open.

* **Geometry.** The [pointed vanishing proposal](Classical/Notes/OneMark.md) through genus 18 would kill all one-ended diagrams through 35 vertices in the stated vertex algebra setting. Review the [genus-15 collision calculation](Classical/Notes/OneMark.md#5-the-collision-that-must-vanish-to-fourth-order) first. The unmarked genus-19 result does not settle genus 19 with an insertion.
* **Algebra.** With positivity and closed agreement through 24 vertices, [six exposed indices](Classical/Notes/OneEnd.md#3-a-result-for-arbitrarily-large-diagrams) suffice for a class of diagrams of unlimited size. A graph on 25 vertices obstructs this assembly. Agreement through 36 and a [rank-424 calculation](Classical/Notes/OneEnd.md#5-the-eight-index-computation) cover every diagram through 25. These statements treat the closed comparisons as assumptions.
* **Avoid repeating a failed approach.** The [representation count](Classical/Notes/FusionPaths.md#a-counting-obstruction) rules out spanning all 15- or 16-index invariants at cost 18. A smaller goal is to construct the individual transition maps in that note from multiplication and verify their traces.
* **Arithmetic.** [Two fixed vectors](Classical/Notes/FixedPair.md) can recover a proposed 3,337-dimensional fixed space at 59 under a cyclicity condition. Existence in Moonshine is untested. Even knowing all products with a fixed input can miss the loss of every nontrivial symmetry fixing the pair, as two small examples demonstrate.

## Arithmetic tensor geometry · 13 December

**[Two vectors and the first symmetry](Classical/FiniteSymmetry.md)** · [Two generators](Classical/Notes/TwoVectors.md) suffice for the positive real primary table under the first four mixed traces. For each algebraic model with a positive real realization this survives away from finitely many primes, allowing finite extensions. [Count the pairs](Classical/Notes/PairCount.md) with the same record, including the input pairings. A second pair gives a symmetry. Existence remains open.

* **What failed.** The [asymmetric table at 19](Classical/Notes/Asymmetric19.md) satisfies the first three identities and even the two-vector spanning property over an extension, yet has trivial geometric stabilizer. It violates the fourth identity. Do not rely solely on generation plus three traces.
* **Next calculation.** For the known order-59 action, [two linear systems](Classical/Notes/FixedQuotient.md#5-two-linear-systems-for-the-known-example) on the 3,337-dimensional blocks test whether the commuting matrices are exactly the polynomials in that action. Even success would leave the task of deriving the fixed space and symmetry from independent hypotheses.

[What worked and what failed](Classical/TensorGeometry.md) · These proposals do not yet force a nonidentity symmetry.

* **Full table.** [Lifting](Classical/Notes/LiftTable.md) starts with exact integral solutions of the trace equations and perfect metric. At a good unramified prime of residue characteristic at least 17, one isometric equivalence of the reductions suffices. At five, find a symmetry nontrivial modulo five and solve the displayed linear system modulo 25. The existence of a suitable table at five is open for unknown candidates.
* **Many copies.** [Descent](Classical/Notes/PowerDescent.md) needs actual comparisons by linear maps. In a self-comparison test motion of one copy against every plain relabeling. Matching tensor costs or obtaining small relative error alone fails.
* **Individual vectors.** [The two-plane example](Classical/Notes/FivePlanes.md) gives 56 normalized square-zero vectors modulo five, eight real charge-$4/5$ lifts and no compatible lift to the specified order-three spectrum. Check characteristic polynomials, since the multiplicity mismatch is invisible to an ordinary trace. The full subalgebra question is still open.

## New questions from the literature

The [survey](Classical/ResearchConnections.md) groups thirteen questions by what a positive answer would explain. Four calculations need review.

* **Multiplication.** [One rotation](Classical/Notes/OneRotation.md) gives a proposed formula for the Potts energy vector from the fixed subspace in the currentless case. It assumes a positive real form and a type-zero order-three action. The unrestricted optimization over subspaces has a saddle at the target. Test the equations on closed subalgebras before trying to prove one exists.
* **Physics.** [Neutral free strings](Classical/Notes/NeutralCount.md) give a sharp comparison of twists within a family already leading to Moonshine. Derive the physical status of the two charge projections. [Five Mathieu examples](Classical/Notes/MathieuCount.md) exclude a selection rule using absence of sign cancellations alone. The example at 23 also limits the K3 interpretation.
* **Geometry.** [Genus 20](Classical/Notes/Genus20Test.md) gives conditional lower bounds on separating vanishing orders if agreement through genus 19 holds. The exceptional case at the middle split only guarantees 21. Test its leading coefficient under a second degeneration.

## First choose the question

| Starting point | What you can reuse | What still needs work |
|---|---|---|
| A specified path from copies of the $E_8$ lattice theory | **Lean checked.** Three copies and two steps suffice and are minimal. At three copies every successful path ends at Moonshine. [Statement](Question.md) · [Exact declarations and reports](QuietChecks/monster-verification.txt) | A [clean independent replay](QuietChecks/Replay.md) remains unconfirmed. The theorem concerns the specified paths. It leaves general Moonshine uniqueness open. |
| The known Moonshine theory | **Classical construction.** [Triality](Classical/Notes/ThreePieces.md) and [two descriptions](Classical/Notes/TwoDescriptions.md) explain mixing. The second note proposes a short simplicity argument using the known inversion centralizer. | Check the [commutator of the lifts](Classical/Notes/TwoDescriptions.md#why-commuting-characters-have-noncommuting-lifts) and the dependence on existing group theorems. To go further, derive a starting symmetry without assuming either description. |
| A free shifted-circle model | **Proposed equivalence.** Under the [precise hypotheses](Classical/Notes/WindingGap.md#the-spectrum-being-tested), a uniform energy gap for all nonzero-winding single-string BPS modes selects Leech at the large end and Moonshine at the small end. The sharp gap is $\sqrt{2/n}$ for twist order $n$. | Explain the preferred direction using independent physics. Track the [compensating strings](Classical/Notes/PhysicalControls.md#the-extra-check-that-changes-the-interpretation) and test whether the gap survives. Ordinary T-duality alone cannot require it. |
| An arbitrary candidate at central charge 24 with no weight-one states | **Conditional criteria.** The proposed [critical-point test](Classical/AxisMoments/TwoCharges.md) uses a positive real form and a stationary point of charge $4/5$ or $6/7$. Other routes use [three commuting involutions](Classical/Notes/Three-involutions.md) or [order-three symmetries](Classical/Notes/DefectTest.md). Read each set of hypotheses separately. | Prove existence of a sufficient configuration or find a counterexample. Another recognition theorem starting from the same configuration would leave this question open. |

**Evidence.** The newer classical notes are AI-generated arguments for human review. An independent AI check, a successful arithmetic test and a Lean theorem answer different questions. The route verification does not cover the later classical claims. No priority claim is intended.

## Before repeating a calculation

* **Circle and modular forms.** The [all-order identity](Classical/Notes/WindingGap.md#the-identity-at-arbitrary-order) extends the [prime calculation](PaperProof.md#6-prime-moves-between-quiet-theories). At composite order the phase sum cancels off-axis weight-one terms. It counts actual crossing charges, not every polar coefficient. [Matching the remaining state counts](Classical/Notes/WindingGap.md#why-matching-state-counts-would-not-have-worked) still fails to match Lie brackets.
* **Multiplication.** Given the grading, metric, common algebra and its actions, the [third-trace argument](Classical/Notes/ThirdTrace.md) proposes recovery of the mixed products up to a common sign. This sharpens the [fourth-trace result](Classical/Notes/MixedRigidity.md). Two traces fail. [Invertible pairings alone](Classical/Notes/PairingControl.md) also fail. The unknown is how to obtain the initial decomposition.
* **Ising axes and coordinates.** [The square-zero bound](Classical/AxisMoments/SquareZeroBound.md) leaves attainment open. [Stable polynomial ranks](Classical/AxisMoments/RankTest.md) can hide 29 solutions versus one. [Nine multiplication vertices](Classical/AxisMoments/Ninth.md) fail for the full ninth moment. A genuine existence argument must explain why formal averages come from actual axes.
* **Geometry.** Start with [genus 18](Classical/Notes/Genus18.md) and the [genus-19 proposal](Classical/Notes/Genus19Proof.md), which would settle the [seven earlier tests](Classical/Notes/SevenTests.md) together. Check the [six marked points](Classical/Notes/MarkedPencil.md) and [generality of the curves](Classical/AxisMoments/Genus19Review.md) before recomputing those tests. Agreement through genus 19 does not by itself give uniqueness or irreducibility.
* **Alternative physical principles.** The [involution argument](Classical/Notes/FirstTwist.md) assumes a current-removing involution. At its first two optima the threshold is strictly above 2,048 twisted ground states. A [coupled example](Classical/Notes/TwistedGroundCount.md) attains 2,048. [Changing the thermal comparison](Classical/Notes/ThermalSign.md#an-adversarial-calculation) can reverse the ranking. A [stronger no-hair rule](Classical/Notes/HairSixth.md) fails even in Moonshine.
* **Partition functions.** The [Carpi–Codogni draft](CarpiCodogni/README.md) concerns the partition function subalgebra and invariant states. Its all-weight claim requires human review. It is distinct from comparing two theories at finitely many genera.

## How to pick up the work

The December 9 handoff ZIP is historical. Its task list predates the later results. To include the survey and subsequent work, check for changes since the [earlier handoff](https://github.com/MaraAlexeev/monster-route-lean/commit/5e606adb7ca3e5775bb9d743a10ce73ddbfe62ac), then search by the hypothesis you plan to use. For example, from the repository root run

~~~sh
git log --oneline 5e606ad..HEAD -- Classical CarpiCodogni
git grep -inE 'winding|crossing|Casimir' -- 'Classical/*.md'
~~~

For a quick check of the published arithmetic and counterexamples, run these with Python 3.9 or later and assertions enabled.

~~~sh
python3 -B Classical/Notes/check_local_rigidity.py
python3 -B Classical/Notes/check_tensor_arithmetic.py
python3 -B Classical/Notes/literature_checks.py
python3 -B Classical/Notes/shifted_circle.py
python3 -B Classical/Notes/check_third_trace.py
python3 -B Classical/Notes/check_pencils.py
python3 -B Classical/Notes/check_genus19.py
python3 -B Classical/AxisMoments/rank_test.py
~~~

**A useful contribution names the first missing implication.** Cite the closest earlier argument, specify which assumption you remove or which step you are independently checking, and test the nearest counterexample. If an approach fails, record exactly what it rules out. When a result changes, link the new argument from the old question and update this guide so another reader can see what changed.
