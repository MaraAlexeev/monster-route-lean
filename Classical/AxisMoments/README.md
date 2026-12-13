# Can multiplication force an Ising axis?

**[The rank gap](../FirstGap.md)** · [The quadratic equation](../Notes/ThirdSolution.md) · [The charge-two exclusion](ChargeTwo.md)

**[Recovering the 24 positions from commutation](RecoverCoordinates.md)**. Starting with a specified sign group, one can erase the coordinates, group products and names of the elements. The commuting relation still determines the Golay geometry. A [32-position test](ThirtyTwoControl.md) shows what can go wrong with the first step.

**[A sharp bound and a tetrahedral symmetry](FirstCoordinateSearch.md)**. The bound is universal under positivity and vanishing weight one. Equality produces the starting coordinate. Whether equality must occur is open. The [exchange proof](FrameSymmetries.md) and the [sign obstruction](FrameSpaces.md) describe what follows if it does.

[Guide for human review](../FirstSymmetry.md) · [Where the proposed arguments stop](../FirstSymmetry.md#what-the-failed-tests-tell-us)

[Quadratic test](Quadratic.md) · [Counting axes](Count.md) · [Review and axis equations](Certificates.md) · [Fourth-order comparison](Fourth.md) · [Source of the extra symmetries](../GeometryAndSymmetry.md)

**Classical research draft · 12 December 2026.** AI-generated proofs and computations for human review. The existence question is open. These notes are separate from the Lean theorem in this repository.

**[Where could the first coordinate come from?](FirstCoordinate.md)** One charge-one stress and a positive value of a quartic would give a 24-dimensional coordinate space. The proposed proof recovers the [three families through a shared frame](SharedFrames.md) and [the Leech lattice](LeechFromProducts.md) from products and traces. The initial stress and strict inequality remain to be forced.

**[Two states can force three coordinates](TwoVectorTest.md).** In the known theory two products of coordinates, say the first with the second and the first with the third, determine the third product. We propose a way to recognize this situation in a multiplication table without first naming any coordinates. The main question is whether every candidate theory must contain such a pair at the required scale.

**[Why 73 directions suffice](EqualDivisions.md).** As the energy is divided equally in continuously many ways, the multiplication rules on the variations must obey a matrix identity. In the known example 144 independent variations are detected by changing the order of two multiplications. More than 72 would suffice for the proposed argument. There is also [a test using one direction](EqualDivisions.md#8-a-test-on-one-direction). [Examples and failures](SplitTests.md) show why the cutoffs matter and why preserving the geometry alone does not select one bit of lost information.

[Six-coordinate proof](SixCoordinates.md) · [Integral charge from three coordinates](ModeDet.md) · [Scalar case](ScalarDirections.md) · [Reproduce the calculations](check_moving.py) · [Literature and original plan](TwoStates.md)

**One critical point would suffice.** The [two-charge argument](TwoCharges.md) starts from a single real solution of $p^2=2p$ of central charge $4/5$ or $6/7$. Even a saddle qualifies. It reduces the question to a [Potts maximum](PottsRotations.md) or a direct Leech identification. Either route gives Moonshine and three independent commuting symmetries of order three. Forcing the first critical point of either charge remains open.

**A result without an assumed axis.** [Two dimension bounds](RankIdentity.md) force the third and fourth mixed trace identities from the first two. The key is that the available spaces in weights three and four have exactly the dimensions required by pairs of weight-two states. This gives a short real rigidity argument. It still leaves open why any nonidentity symmetry must exist.

## Can a physical process reveal the symmetry?

**[A test using local probabilities](LocalDisturbance.md).** Repeat a compatible quantum channel and average over the number of repetitions. Suppose the worst change in any local yes-or-no probability is strictly below two thirds, yet the average removes more than half the directions at one energy. The proposed proof identifies Moonshine from these two inequalities. The known example passes at energy three by just 1,024 directions. A thermal average hides the effect at every positive temperature. Finding a process that meets both requirements from the physics alone remains open.

**[A test using multiplication](ReversedDirections.md).** A channel that reverses 62,780 primary directions at weight two must already be a symmetry. At 96,257 directions the proposed involution calculation would identify Moonshine. Two cubic identities test a proposed negative space of the latter size using products with at most eleven inputs.

## How much of a sign change is enough?

Imagine assigning a plus or minus sign to each direction in an orthonormal basis. Multiplication should respect the usual sign rule. For instance, the product of two negative directions should lie in the positive space. We can measure the error by adding the squares of the multiplication coefficients that violate the rule.

* **A partial symmetry.** [Omit any three directions](PartialSymmetry.md) and discard all coefficients involving them. Under the two rank bounds, the initial trace and metric assumptions and the unit slice bound, every orthogonal symmetry of the restricted cubic extends uniquely to the full table.
* **An approximate symmetry.** [An error of at most 138,580](ApproximateSign.md) in the specified normalization implies an exact sign change with at most 600 more or fewer negative directions. The subspaces can change. In particular, if 98,304 visible directions are negative and the rule holds on all visible triples, we can leave up to **twenty** directions unassigned. The proposed lifting and involution arguments would then identify Moonshine.
* **Why random averages fall short.** Even in Moonshine, the [first eight billion moments](RandomSigns.md) of a random splitting's score at the target dimension agree with those of a distribution in which every splitting misses that tolerance. This limits what positivity of the averages alone can prove.

**What could select the first splitting?** The error bound would be useful if the eigenspaces of multiplication by a single carefully chosen vector could supply the two signs. We have yet to find such a vector from the hypotheses alone.

The same two rank bounds also give [the fifth trace up to an alternating term](FifthFromRanks.md) and [positive averages through degree six for the Ising equations](SixthFromRanks.md), even for an abstract table with the stated trace and metric assumptions. The equations pass these tests without our having to produce a single axis. We do not know whether the averages must come from a distribution on actual solutions.

## The idea in a minute

An Ising axis gives a symmetry that changes the signs of some states and fixes the others. Two perpendicular axes give commuting copies of the Ising model. Under the hypotheses below, [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) proved that such a pair identifies Moonshine. The [reconstruction note](../Notes/Two-Ising-vectors.md) follows the pair back to a shortest line in the Leech lattice. [A rotation relating different lattice descriptions](../Notes/ThreePieces.md) accounts for symmetries beyond those of a single lattice description.

Can we start with the multiplication rules alone and deduce that such directions must occur? For the statements about Ising vectors, consider a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24 with no states of weight one and with a compact real form.

Remove the energy direction from the first nontrivial space. In the remaining 196,883 dimensions, let $x_a$ be the component of a real Ising axis. Can we measure the squared length of every vector $u$ from its projections onto these directions, even allowing subtraction? In symbols, we ask for a single choice of real coefficients such that

```math
 (u,u)=\sum_a c_a\,(x_a,u)^2 \qquad\text{for every }u.
```

The [quadratic test](Quadratic.md) shows how this would force a perpendicular pair. Count how often two axes share a neighbor at a specified angle. Without perpendicular axes the count would put every axis in one orbit. Averaging would then give equal weights, incompatible with the allowed angles. **The open problem is to prove this squared-length formula for actual real axes.**

Two independent AI reviews checked the counting and algebraic implications of that test. The [review note](Certificates.md) gives a smaller system of defining equations and an example that exposes a gap between interpolation and proof from generators.

**Another way forward is to count the axes.** [The counting argument](Count.md) needs no information about their distribution. More than 7,199,743,533,955,426 distinct axes would suffice. The standard example has over 13,500 times that many. The [algebraic question](Count.md#3-an-algebraic-target-with-room-for-error) is how much of the formal polynomial rank remains after restriction to actual solutions.

## New calculations

* [Four high directions after one Ising vector](FourPeaks.md). On the 4,371-dimensional space where the axis acts by one half, look for four orthogonal unit vectors with $\|x^2\|^2>31/5$. A contradiction between two traces would force Moonshine. We have yet to force the axis or these directions.
* [A sixth moment from the same quartic](BabyMoments.md). Its rank bounds the number of peak lines by 13,571,955,000, with equality in Moonshine. A [positive eighth moment of the same rank](BabyLift.md) would give the actual lines. The [square rule](BabySquare.md) excludes every formula built by contracting up to six copies of the quartic.
* [The complex peak equations](PeakIdeal.md). Every projective solution is real and simple. In the 4,371-dimensional space of a given Ising vector, multiplication by a nonzero vector has rank 1,939 on the peak lines and at least 2,354 everywhere else. We do not yet know if any line of the smaller rank must exist.
* [A multiplication table with no symmetry](StrictNorton.md). In the full dimension 196,884, the first two mixed traces and even strict positivity on alternating pairs allow a trivial automorphism group. The example fails the weight-three rank test, the third mixed trace and the cubic bound required of a vertex operator algebra.

* [One critical point at either of two charges](TwoCharges.md). On the unit sphere it is enough to find any stationary value strictly between $\sqrt{224/25}$ and $\sqrt{80/7}$. The argument at charge $6/7$ finds three Ising vectors on the peaks of a cubic in two variables.
* [From a triangle to Moonshine](TriangleToMoonshine.md). The earlier [pair criterion](TriangleToMoonshine.md#a-test-using-just-two-real-states) asks for two charge-$4/5$ directions with specified products. The [two-cusp test](SignedSpectra.md) rules out nine possible charges for a local maximum.

* [One Potts maximum forces three rotations](PottsRotations.md). The [783-dimensional cubic](PottsCubic.md) satisfies a matrix identity that [forces 306,936 root rays](RootExtraction.md). Their [Ising signs](PottsRoots.md) produce the rotations. The first local maximum is still an assumption.
* [All roots of the Conway–Parker algebra](RootLaw.md). The fourth moment of Höhn's family of reflecting roots yields the same matrix identity. It forces every complex solution of the root equations in this example to be reflecting.
* [Eight flat directions force twenty-three](FlatDirections.md). At a local maximum of height $2\sqrt2$, eight directions of zero second derivative suffice for a family of maxima and two perpendicular Ising axes. The [weight-four identity](FlatModes.md) uses only low grades and traces. [A counterexample](FlatDirections.md#a-counterexample-when-holomorphicity-is-dropped) has seven flat directions at a unique maximum when holomorphicity is dropped.
* [One large derivative gives two perpendicular Ising axes](Slope.md). For a unit vector, measure the length of the component of its square perpendicular to it. The upper bound is $2\sqrt2$. A single value of at least $2.81$ would identify Moonshine. Forcing such a value remains open.
* [Where a local maximum becomes a saddle](LeechBoundary.md). In Moonshine the widest neighborhoods of charge-one local maxima have 552 nearest boundary points. The paths to them give the 276 equiangular lines, and the cubic at each endpoint recovers a perpendicular pair.

* [How large must a local maximum be?](MixedMaximum.md) A modular identity excludes the old charge-two example. A new integer spectrum survives that identity and 54 tests on products. These are numerical data only.
* [Ninth moment](Ninth.md) tests how far the multiplication diagrams can recover the reference axes. The [five-dimensional alternative](CancellationAudit.md) focuses on a single quartic summand. The [first two maps](FirstTwo.md) are independent. Reaching five would settle one finite step.

## What we can prove under explicit hypotheses

| Starting point | Conclusion proposed for review |
|---|---|
| Squared length is a signed sum of squared projections onto centered axes. | [Two counts of paths of length two](Quadratic.md) and an angle bound force a perpendicular pair. |
| The cubic is a real linear combination of cubes of centered axes. | [A polynomial of degree three](Pair.md) forces a perpendicular pair. The computation needs no orbit sizes. |
| The closed multiplication diagrams through 32 vertices agree with Moonshine, and the real metric is positive. | [Three cuts of a single diagram](Fourth.md) give all 146 equivariant operators on the fourth symmetric power. One can assign consistent averages through degree eight, positive on squares through degree four, with the same rank as Moonshine. |
| The reference invariant tensors and their joins can be copied through eleven free indices. | [Two quadratic identities](AxisConstruction.md) force the coordinate operators to commute. Joint eigenvalues give actual points with the needed third moment. [An independent calculation](CommutatorAudit.md) checks the last step. |

An [alternative argument](TenSlots.md) used transfer through ten free indices and three extra scalar checks. [Two cancellations](SixIndices.md) reduce this to one extra scalar. A rank calculation shows why two families of linear tests together still miss that scalar.

**The closed-diagram comparison does not yet establish either transfer hypothesis.** The number of vertices counts multiplications in a formula. The number of free indices counts inputs and outputs. A bound on one gives no automatic control of the other. The [proposed genus comparison](../Notes/Genus18.md) through genus 17 would give the closed-diagram hypothesis. An [independent review of genus 19](Genus19Review.md) found a point about the simultaneous choice of marked points worth clarifying. The fourth-order proof needs no genus-19 vanishing theorem.

### What failed and what to try next

* [Positive averages can exist with no axis](Counterexample.md). A real commutative algebra, even in the target dimension, passes the two quadratic axis equations in moment tests through degree twelve. A genuine solution would require a nonintegral number of coordinates to take a specified value. This example fails the stronger Moonshine trace conditions.
* [Looking at fewer than five tensor positions at a time](LocalSupport.md) cannot distinguish the required last component from three other components of the fifth tensor power. The calculation reduces the first possible connected tests to seven cycle patterns. The next direct experiment is to compute their actions on all four components.
* The [quadratic test](Quadratic.md#what-to-try-to-disprove) suggests a concrete challenge. Can a trace-one quadratic form vanish at every real solution of the two axis equations? Ruling that out would suffice. The [algebraic approach](Quadratic.md#an-algebraic-way-to-attack-the-open-condition) explains why the full fusion equations force even complex solutions to be real. The [earlier cubic test](Pair.md) used a third moment as well.

The [research plan](../ResearchPlan.md) starts with the first possible loss of the quartic rank bound. The [rank test](RankTest.md) gives two small systems with identical early ranks and different numbers of solutions, together with a sufficient condition for counting the points.

## Reproducing the calculations

Use Python 3.9 or later with assertions enabled. The arithmetic uses the standard library. Run in this directory. These checks need no external data.

```sh
python3 -B rank_identity.py
python3 -B partial_symmetry.py
python3 -B random_signs.py
python3 -B fifth_from_ranks.py
python3 -B sixth_from_ranks.py
python3 -B sixth_fusion.py
python3 -B sixth_independent.py
python3 -B strict_norton.py
python3 -B two_charges.py
python3 -B flat_directions.py
python3 -B slope.py
python3 -B peak_ideal.py
python3 -B baby_moments.py
python3 -B baby_lift.py
python3 -B baby_square.py
python3 -B triangle_potts.py
python3 -B potts_cubic.py
python3 -B root_graphs.py
python3 -B root_counts.py
python3 -B geometry_test.py
python3 -B moment_bound.py
python3 -B quadratic_test.py
python3 -B rank_test.py
python3 -B mixed_maximum.py
python3 -B signed_spectra.py
python3 -B ninth.py
python3 -B pair_test.py
python3 -B check_axes.py --cross-check
python3 -B independent_hexagon.py
python3 -B counterexample.py
```

For the remaining tests use the [GAP Character Table Library](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html), [release 1.3.11](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz). Extract `ctbllib-1.3.11/data/ctomonst.tbl` and place the file as `ctomonst.tbl` in this directory. The parser in `molien.py` checks its SHA-256 digest. The table is external data and is not included here.

```sh
python3 -B molien.py
python3 -B local_support.py
python3 -B schur_check.py
python3 -B top_scalar.py
python3 -B seventh.py
python3 -B next_moments.py 7 8
python3 -B two_blocks.py
python3 -B fourth.py
python3 -B eighth.py
python3 -B local_words.py
python3 -B cancellation_audit.py
python3 -B ninth_relations.py
python3 -B ninth.py --rebuild
```

The longer programs can take several minutes. [The early moments](AQuestionAboutAxes.md) and [their separate check](HexagonReview.md) explain the normalization. [The fourth-order proof](Fourth.md) gives the rank certificate and the arithmetic for the eighth moment. [The Schur complement calculation](SchurCheck.md) provides an alternative positivity check and exact spectral data.

In the polynomial outputs, `x` is one leaf, `(uv)` is the projected product of two branches, `E` pairs two branches, `T` applies the cubic to three, and `R` takes the trace of a cycle of multiplication operators. A space separates factors. The short list in `next_moments.py` deliberately ends with a **positive** residual in degree eight. The last diagram tested is linearly dependent. Its dependence has zero residual, which is a different calculation. The program `eighth.py` adds the missing diagram. The final determinant in `fourth.py` should be $37907$ modulo $1000003$.

These programs check arithmetic conditional on the inputs and the mathematical reductions. They cannot verify the proposed geometric vanishing, the existence of a competing algebra, or the missing squared-length identity.

[Return to the project](../../README.md) · [Licenses for reuse](../../LICENSING.md)
