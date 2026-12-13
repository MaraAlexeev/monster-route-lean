# Technical notes and independent checks

**[Research guide](../Discoveries.md) · [Rank gap](SignRank.md) · [Fifth trace](SignBias.md) · [One quadratic equation](ThirdSolution.md) · [Complex search](ComplexSearch.md) · [Charge two](../AxisMoments/ChargeTwo.md)**

[All eight power obstructions](../FirstGap.md#reading-the-geometric-obstruction) · [Exchange fields](LowPowers.md) · [Scalar comparison](Delay.md) · [The last coefficient](SixthOrder.md)

[Research handoff](../../ResearchStatus.md) · [Classical index](../README.md) · [Short guide for human review](../ForReview.md) · [Carpi–Codogni manuscript](../../CarpiCodogni/README.md)

These are selected working arguments by AI agents, including disagreements, corrections and competing approaches. “Independent” means a separate model pass. It does not imply verification by a mathematician. The opening handoff gives the current assessment where earlier notes differ. A strengthening proposed inside a review still needs its own check. References called “additional notebook” name supplementary local files outside this selection. The main arguments and the reports most relevant to them are included here.

## A test for all sizes · 13 December

[Guide and checks](../AllSizes.md) · [One missing direction](OneMissing.md) · [Sharp bound and sign](SharpSign.md) · [Two iterations](Saturation.md) · [Finite agreement counterexample](CyclicPair.md)

[Hyperelliptic curves](Hyperelliptic.md) · [Weight-six obstruction](OddSix.md) · [Triple collision correction](TripleCollision.md) · [Two conditional rank tests](../AxisMoments/Closure.md)

## Multiplication with one free end · 13 December

[Overview](../FirstDirection.md) · [One marked point](OneMark.md) · [One-ended diagrams](OneEnd.md) · [Finite comparison and counting obstruction](FusionPaths.md) · [Fixed pairs](FixedPair.md)

[Degree tests](check_one_mark.py) · [Graph cuts](check_one_cut.py) · [Ordered ranks](../AxisMoments/one_end_ranks.py) · [Eight-index rank](../AxisMoments/tree_eight.py) · [Character calculation](../AxisMoments/fusion_depth.py) · [Fixed-space tests](check_fixed_pair.py) · [Reference data and commands](OneEnd.md#reproduction)

## Arithmetic tensor geometry · 13 December

[First symmetry](../FiniteSymmetry.md) · [Two-vector proof](TwoVectors.md) · [Finite counts and signs](PairCount.md) · [Asymmetry at 19](Asymmetric19.md) · [Fixed space at 59](FixedQuotient.md) · [Arithmetic](check_two_vectors.py) · [Graph](check_asymmetric19.py) · [Independent cyclic certificates](check_cyclic19.c)

[Overview](../TensorGeometry.md) · [Lifting](LiftTable.md) · [Tensor powers](PowerDescent.md) · [Modulo-five test and counterexamples](FivePlanes.md) · [Exact checks](check_tensor_arithmetic.py)

## Research questions from the literature · 12 December

[Survey](../ResearchConnections.md) · [One rotation and the Potts operator](OneRotation.md) · [Sewing in genus 20](Genus20Test.md) · [Neutral free strings](NeutralCount.md) · [Mathieu eta products](MathieuCount.md) · [Arithmetic checks](literature_checks.py)

## Circle and symmetry · 12 December

[Overview](../CircleAndMonster.md) · [Energy gap and all-order identity](WindingGap.md) · [Mixing symmetry and simplicity](TwoDescriptions.md) · [Arithmetic checks](shifted_circle.py)

## Geometry and symmetry · 11 December

Start with [the short overview and review questions](../GeometryAndSymmetry.md).

* [Three pieces and the rotation](ThreePieces.md) · [Individual states](FollowTheTurn.md) · [Finite checks](check_triality.py)
* [Genus 18](Genus18.md) · [Genus 19](Genus19Proof.md) · [Six marks and two double points](MarkedPencil.md) · [Degree checks](check_genus19.py)
* Earlier approach · [Fifteen orders](Genus19.md) · [Two more handles](TwoMoreHandles.md) · [Seven proposed tests](SevenTests.md) · [Arithmetic](check_pencils.py)

## The first return and its scope

* [The Monster from the first return](HairFirstReturn.md)
* [Why a polyhedral split cannot return at sixteen](HairRotationTest.md)
* [How accurately must we see a return?](HairReturnAccuracy.md)
* [An approximate stress can be corrected](HairReturnRepair.md)
* [Evening results and further questions](HairDecemberAddendum.md)

## Finiteness, simplicity and the source of the extra symmetries

* [Why the full symmetry group is finite and simple](HairNoThree.md)
* [Independent check of the two-octad argument](HairNoThreeReview.md)
* [Why one sign leads to two more](HairExchange.md)
* [Reciprocal frame signs without assuming triality](HairReciprocalReview.md)
* [Two energy evolutions give the extra rotation](HairReturns.md)
* [Review of the half-period argument](HairReturnsReview.md)
* [A mixing symmetry from the first transverse momenta](HairObservable.md)
* [What the first transverse shell determines](HairThresholdLatticeReview.md)
* [Recovering the families from the minimizing stresses](HairClosest.md)

## Temperature, measurement and obstructions

* [What survives when the energy cutoff is removed?](HairWarmLines.md)
* [Can a stable energy measurement pick a direction?](HairPhysicalMechanism.md)
* [Why an indivisible energy channel can still grow too fast](HairThresholdOrigin.md)
* [What critical point counts can see at charge one](HairCriticalForcing.md)

## The smaller finite genus bound and its inputs

* [Transferring identities to a complex rival by counting polynomials](HairGenusAdvance.md)
* [Independent check of the finite genus comparison](HairGenusAdvanceCheck.md)
* [A gap around the symmetry orbit](FirstOrbit.md)
* [Review of the tetrahedron and orthogonal average](Review-FirstOrbit.md)

## One adjustable contribution

* [A continuously adjustable energy in a theory with finite symmetry](HairMoving.md)
* [One moving stress tensor gives an even free boson](HairSingleFlex.md)
* [The even products of one current determine Moonshine](HairOneAxis.md)
* [Independent review of the moving stress tensor](HairArcAudit.md)
* [A rank-one even Heisenberg algebra and the missing current](HairPoleReview.md)
* [Where the moving charge-one stresses meet](HairAxisGeometry.md)
* [Independent check of the three meeting families](HairSheetReview.md)
* [Energy in every direction](HairFrame.md)
* [Independent check of the unitary frame theorem](HairFrameAudit.md)
* [Review of the quadratic frame argument](HairFrameReview.md)
* [Keeping the stress of every current direction](HairDirectionReview.md)
* [A moving charge-one stress recovers a Leech space](Reason-geometry.md)

## The sparse spectrum and the single-vector question

* [How sparse can an infinite spectrum be?](HairSparseLine.md)
* [Independent review of the sparse count](HairTubeReview.md)
* [Which energy levels can be silent?](HairEnergyReason.md)
* [Independent review of silent levels](HairEnergyAudit.md)
* [Why a charge-one line cannot be bare](ForceMotion.md)
* [Independent review of the charge-one Fourier argument](Review-Fourier.md)
* [One unit of central charge suffices](One.md)
* [Review of the charge-one criterion from the rank argument onward](Review-One.md)
* [Review of the charge-one argument and the ordinary lift](Review-OneStart.md)
* [Recovering the ordinary sectors before taking invariants](Unfold.md)
* [Review of Unfold and a holomorphicity argument](Review-Unfold.md)
* [A numerical constraint in the icosahedral case](Icosahedral-boundary.md)
* [Six forced multiplicities in the icosahedral case](Rotation-counts.md)
* [Check of the order-two and order-three rotation counts](Review-rotation-counts.md)
* [Review of the solvable descent in ForceMotion §6](Review-descent-polyhedra.md)
* [How two Ising models recover the Leech lattice](Two-Ising-vectors.md)
* [Independent review of the two-Ising-vector argument](Ising-referee-private.md)
* [One periodic part of the energy](LeastFactor.md)

## The one-bit argument

* [Losing one bit forces a symmetry](HairSign.md)
* [Referee report on HairSign](HairSignReport.md)
* [Half density forces an actual involution when a current is missing](HairHalfAudit.md)
* [Referee check of the exact switch](HairSwitchReview.md)
* [How much can we keep when continuous symmetry disappears?](KeepHalf.md)
* [Independent check of the extremal inclusion](BlindMinimum.md)
* [Can thermal equality force an involution even without currents?](HairBeyondCurrents.md)
* [Private initial review of the thermal equality argument](HairBeyondReview.md)
* [The thermal trace estimates](HairZhuReview.md)

## Triality and the geometry of meetings

* [Why triality preserves the products of Moonshine](LeechReason.md)
* [The Monster from a list of triples](HairTriangles.md)
* [The graph of meeting families already determines the Monster](HairAtlasGeometry.md)
* [What the meeting triples determine](HairTripleReview.md)
* [Recovering the Monster from distances](HairDistances.md)
* [Recovering all distances by gluing quadratic forms](HairGluing.md)
* [Independent review of the quadratic gluing argument](HairGlueReview.md)
* [Can one bend the geometry while keeping each family rigid?](HairMetricRigidity.md)
* [Which repetitions of the geometry can be ruled out?](HairClosedPlanes.md)
* [How much of the metric is forced by a meeting?](HairGluingControl.md)
* [When four positions force seven families](HairForcedMeetings.md)
* [Private review of the four-position argument](HairPlaneAudit.md)
* [Finite Euclidean tests for the meeting rules](HairFiniteMatching.md)
* [How to recover multiplication from the points](Interpolation.md)
* [Review of interpolation from the crossings](Review-interpolation.md)
* [Three Leech descriptions meet in 24 places](Crossings.md)
* [Counting the Monster from a single Leech lattice](GlobalGeometry.md)
* [Counting the symmetries that change the Leech construction](FiniteSize.md)

## Multiplication, finiteness and the original question

* [How much freedom is left in Moonshine?](Finiteness.md)
* [Finitely many possible Moonshine cubics](Local-algebra-next.md)
* [Reconstruction from the Griess algebra](Orbifold-next.md)
* [Private referee report on reconstruction](Review-reconstruction.md)
* [Reading the mixed traces from the sphere](Sphere.md)
* [Three switches and the Monster](Three-involutions.md)
* [From 59 to the Monster](Fifty-nine.md)
* [Why does the Monster exist?](WhyNow.md)
* [Why does the Monster exist?](ThreeBlocks.md)
* [Why 24? A second explanation from physics](WhyTwentyFour.md)

## Partition functions and their limitations

* [Recovering a unitary VOA and its automorphism invariants](HairBlindPartition.md)
* [Two different simple VOAs with the same partition functions in every genus](HairNonunitary.md)
* [Reconstruction can fail even with no weight-one states](HairZeroCurrents.md)
* [Independent review of the affine deformation and its fixed algebra](HairDeformationReview.md)
* [When positivity on just one side suffices](HairInner.md)
* [Review of one-sided reconstruction](HairInnerReview.md)
* [A finite genus test against Moonshine](HairFiniteGenus.md)
* [Independent review of the finite genus bound](HairGenusBoundReview.md)
* [One-sided reconstruction at Moonshine](HairComplexCheck.md)
* [An even Heisenberg subalgebra determines Moonshine](HairEnergyExtension.md)

## Gravity, observations and failed selection rules

* [Can cutting and rejoining circles reveal more than ordinary gravity probes?](HairQuestion.md)
* [A check and a control for the uniform-circle question](HairQuestionReview.md)
* [How long can the states remain indistinguishable?](HairThreshold.md)
* [Why the extra one matters](HairStress.md)
* [The first failure of a broader no-hair law](HairSixth.md)
* [A finite delay from geometry](HairGravitySums.md)
* [The same-energy experiment fails at six](HairSameEnergy.md)
* [One circle prepared by geometry](HairSmooth.md)
* [Independent check of the two-circle preparation](HairSmoothReview.md)
* [Where is it impossible to get the vacuum?](HairVacuumReason.md)
* [A half turn and a possible reason for the Monster](HairHalfTurn.md)
* [Independent review of the vacuum zeros and the half turn](HairZeroReview.md)
* [Can parity force the half-turn sign?](HairParity.md)
* [Can a cancellation identify Moonshine?](HairScan.md)
* [Independent review of the cancellation scan](HairScanReview.md)
* [Can real gravity measurements recover the chiral answer?](HairRealGravity.md)
* [Why should gravity delay the first observable difference?](HairWhy.md)
* [What singles out Moonshine?](HairNext.md)

## Supporting calculations

These earlier Python calculations accompany the trace and counting notes. They are included for inspection and were not rerun for this handoff.

* [`five_point_check.py`](five_point_check.py)
* [`check_local_rigidity.py`](check_local_rigidity.py)
* [`full_trace_check.py`](full_trace_check.py)
* [`cross_count.py`](cross_count.py)
* [`casimir_check.py`](casimir_check.py)
* [`mixed_check.py`](mixed_check.py)
