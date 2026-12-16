# Questions for independent readers

[The papers](README.md) · [Supporting calculations](../Calculations/README.md) · [Rendered articles](https://maraalexeev.github.io/monster-route-lean/papers.html)

These are AI-generated proposals. Three independent AI readings examined mathematical failure modes, the implications for the larger question and the clarity of the presentation. The review led to corrections in the normalization of the path estimate, the distinction between two spaces of dimension 1,938, and the treatment of loops and remaining poles in the genus-twenty proof. No human endorsement is implied.

## Testing another geometry

* [One sign test](../Calculations/Plane/FrameTest.md) replaces the explicit singleton cycles. Is membership in the bit group independently motivated? Check the use of traces at the zero codeword, the [cancellation of the overlapping matrices](../Calculations/Plane/CycleFreedom.md), and the [rotation argument](../Calculations/Plane/Gauge.md). Why do the four candidate sign patterns reduce to one when a third power is included?
* In the [paired calculation](../Calculations/Plane/OrderAudit.md), check the common right factor in both fields before the orbit argument. Check that the involution is recovered from its full positive space, and that the two appearances of 506 have been kept separate.

* For [the affine argument](../Calculations/Plane/TriangleDimension.md), try to avoid the translation conclusion by using a nonsemisimple action, or by changing fields. Check the outside switch in characteristic two. For [the local proof](../Calculations/Plane/TriangleCertificate.md), the root calculation precedes the quotient. Verify every descent at a fixed vector. Can the long word be replaced by a short geometric argument? Check the failure of faithfulness in [the seven-mirror model](../Calculations/Plane/SevenMirrors.md) before using the model on more than the six switches.

* For [the two-frame argument](../Calculations/Plane/TwoFrames.md), check the step from one extra shared operation to recovery of the omitted switch. Compare the two finite counterexamples with the hypotheses. For [the spider calculation](../Calculations/Plane/SpiderTest.md), check the cancellation in each pencil and the two normal closures in the affine group. Check the [ring reflection](../Calculations/Plane/RingReflection.md) at switch 15 and the use of the braid before inferring the six-node identity. Can one motivate the common operation independently of the target group?

* For [Two moves from thirteen points](Flag.md), try to change the star signs while passing the local tests. Check [the proposed recovery from commuting lines](../Calculations/Plane/LineRigidity.md), especially the hidden pair comparisons and the extension across the radical of the trace-zero subspace. The [six free signs](../Calculations/Plane/OrbitSigns.md) must survive every word test. Audit the common signed basis change and the local action on frame labels. In [the proposed ternary centralizer proof](../Calculations/Plane/Centralizer3.md) an early version assumed that a trace isometry preserved matrix rank. The revised proof separates the fixed orbits by their symmetric squared norms and then uses support of size 506. Check that only justified invariants are used at each step.
* For [Three sign changes](Crayon.md), verify the lifting argument modulo 127 and the count with **both** directions of triality. The frame stabilizer can exchange the two directions. Check that the partner upper bound applies to the full stabilizer and that the ten starting pairs and twelve words attain it.
* For [Thirteen points](TwoMoves.md), separate the arithmetic equality from group existence. Check the cutoff for the reduced forms and the dependence on the marked incident pair. The two word tests use the same matrix software.
* For [Consistency through eight](ThroughSix.md), try to find a regrouping with more than three factors on one side or a use of a zero mode before it exists. In particular, distinguish the full sixth matrix from the restriction at seven, where spanning has already been proved.
* In [Consistency through five](ThroughFive.md), audit the number of copies of the cubic in each projected mode block. Check that the mixed identity with coefficient 156 is used only on $N\times U$. It is false on $N\times N$. The sixth-grade argument needs a different comparison.

* [Testing the product](Recursion.md) uses all raising modes in the Gram calculation, then a smaller spanning family for the zero modes. Check the two inductions in §5. Commuting an operator with translation can leave the output weight unchanged in one term. The second induction is essential. The [independent grade-three calculation](../Calculations/Extremal/ThirdTrace.md) offers another check of the initial conditions.
* In [Positivity](Positivity.md), check the singular Gram system at charge one half and the induction on descendants even if the original form is degenerate. The starting real form is a hypothesis.
* In [The cubic Lie relations](Jacobi.md), verify the slot permutations in §5 and the calculation of the two moments in §3. The tangent dimension estimate is for the alternating Grassmannian, before division by changes of coordinates.
* In [Separation](Separation.md), test the cross terms from changes of metric in §4. An earlier estimate counted the off-diagonal column only once. The corrected estimate uses a stronger inequality to pay for both copies. The conclusion asserts existence of an isometry. A given approximate match may fail to extend.

## The dimension bound

Start with [the common vacuum coordinate](Capacity.md). Can you independently derive the signs in (4) and the vacuum Gram coefficient in §3? Next check that the trace contractions use ordered tensors throughout §4. The finite-dimensional conclusion distinguishes the two cyclic orders in the fourth trace.

The [equality addendum](../Calculations/Extremal/Equality.md) is separate. Check the hypotheses of Tuite and Van’s equation and derive the indicial polynomial directly. That particular module argument stops at grading-restricted generalized modules. The separate proof below removes the restriction. An earlier proof of the same inequality under these hypotheses would be especially useful. No priority claim is made.

## From equality to symmetry

* In [Four Casimirs](FourModes.md), check cancellation of the four rows and the use of a primary **on the left**. The vector being tested need not itself be primary. Audit the argument on admissible modules independently of the character calculation.
* In [the projective reconstruction](Quadrics.md), try to recover the scalar line without a marked metric. Check transposition in the contracted projector, the two mixed blocks, and the difference between an induced projective map and an isomorphism of the entire quotient. The perturbations of §7 are a control for balance alone.
* [The calculation at weight twelve](../Calculations/Extremal/Higher.md) distinguishes an actual operator on primaries from a compression. Check the transition at weight seven.

## For algebraic geometers

Start with [the genus-twenty paper, §§2 and 8](Genus20.md#8-verification-guide). The question is whether an unmarked section of the twelfth power of the Hodge determinant vanishing twice along the irreducible boundary must vanish everywhere.

1. Can the ten-branch exclusion be verified on the ordered smoothing chart for every complementary curve, including loops? The most delicate proposed input is [the calculation at the marked node on a K3 surface](../Calculations/ElevenFlags.md). Check the division by the ramification curve and the lift of the Hessian term. A different proof of this one local assertion would be especially useful.
2. Do the pencil families dominate with the prescribed fixed marks, and do the normalized covers give precisely the stated cotangent and collision degrees? Check [the quartic calculation](../Calculations/QuarticVerification.md) first.
3. Under those two assumptions, try to break the passage from ordinary pole orders to stable orders on a tree, the [cycle specialization](../Calculations/CuspAudit.md), or the [two-residue argument](../Calculations/FinalCheck.md). A failure in the cycle specialization could be tested against the [alternate proof proposal](../Calculations/AlternateBalance.md).

## For algebraists and combinatorialists

Start with [Two interior energies](TwoEnergies.md). Verify the switch between the primary and full traces. The order of the four inputs matters. Does the equality proof produce the complete binary addition law on the 496 axes? The 31 sets of 16 depend on the chosen hyperbolic coordinates. The claim concerns a partition, not a canonical labeling.

The result would be much stronger with a proof that even one qualifying split exists. An argument using moments should survive the [second charge-two control](../AxisMoments/ChargeTwo.md). An argument using only the constrained Hessian should survive the local charge-four-fifths test. Any proposed contradiction needs to say where global maximality or a further product relation enters.

For the [three-level classification](ThreeEnergies.md), try replacing the resultant calculation with [the four-prime argument](../Calculations/Three/README.md). For [the Potts argument](PottsFromTraces.md), check the rank inference in §3, the four-form in §5 and the transfer from the complex cubic to the entire real algebra in §§6–8. See the [checks and dependencies](../Calculations/Three/Review.md).

## For mathematical physicists

Check the contribution of the scalar line to the fourth and fifth trace contractions, and the normalization of the primary projections in [the higher-weight paper](PhysicalAction.md). The weight-four conclusion concerns the primary compression. The extra proposed blocks in [the technical check](../Calculations/PhysicalAudit.md) have a separate status.

## Scope of the review

[Technical referee report](../Calculations/PaperReferee.md) · [Implications and next tests](../Calculations/ResearchReview.md). The reports refer to the draft at review time. The principal editorial corrections appear in the current papers.
