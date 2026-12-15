# Which constraints explain the multiplication laws?

*Research plan, results and objections · 15 December 2026 · AI-generated proposals awaiting human review*

**Start with [the dimension bound](../../Papers/Capacity.md)** · [Rendered paper](https://maraalexeev.github.io/monster-route-lean/capacity.html) · [Consequences at equality](Equality.md)

## Can there be a second geometry?

**[Through weight eight](../../Papers/ThroughSix.md).** The comparison for three tensor factors includes the entire weight-six matrix. It uses the [through-sixteen contraction proof](Through16.md), [automatic zero modes](Automatic.md), [pairing calculation](SmallSpan.md) and [triangle of commutator differences](Triangle.md). The next unresolved step in the reconstruction is weight nine.

Run the following here with assertions enabled. The rank computation additionally needs the external character table described in [the reproduction guide](../../AxisMoments/README.md#reproducing-the-calculations). Run its command in Classical/AxisMoments with the table in that directory.

    python3 -B coverage.py
    python3 -B check_words.py
    python3 -B triangle.py
    cd ../../AxisMoments
    python3 -B ../Calculations/Extremal/three_slots.py

In six free indices the layered selection has rank 195 modulo 1,000,003. Adding the four-vertex stars raises the rank to 196, matching the reference character bound. Finite word checks complement the written arguments about arbitrary grades.

**[Tests through weight five](../../Papers/ThroughFive.md).** We propose that these are automatic from the four trace identities. [An independent fourth-grade calculation](FourthTest.md) checks symmetry directly. [A mixed identity in grade five](Cross156.md) removes an apparent need for larger contractions. The same identity fails on the diagonal pair of subspaces.

1. [Reconstruction](../../Papers/Recursion.md) gives a recursive test with one remaining type of commutator. [The independent weight-three trace](ThirdTrace.md) checks its initial action. [Propagation](../../Papers/Positivity.md) removes the high-weight positivity tests. The test for consistency still runs over every grade.
2. [Jacobi](../../Papers/Jacobi.md) describes all cubic bracket relations and constrains motions of the alternating system. Nearby balanced systems can fail this test.
3. [Separation](../../Papers/Separation.md) proves that matching all but 650 dimensions of the systems of quadrics suffices. No lower bound on the common dimension is known that would force such a match.

Run the arithmetic checks with Python 3.9 or later from this directory. They have no third-party dependencies.

```sh
python3 -B fourth.py
python3 -B cross156.py
python3 -B adjacent.py
python3 -B check_positivity.py
python3 -B check_three_point.py
python3 -B jacobi.py
python3 -B separation.py
```

These scripts check identities and inequalities. They do not run the recursion on a 196,884-dimensional algebra.

## Does equality force the Monster?

[Four Casimirs](../../Papers/FourModes.md) proves a stronger spanning statement in our setting than the known cutoff in [Miyamoto, Theorem 1](https://arxiv.org/pdf/2312.02427#page=2), and derives regularity and holomorphicity. The conjecture that all positive equality cases give Moonshine is equivalent to the corresponding positive version of the classical uniqueness problem.

[The projective reconstruction](../../Papers/Quadrics.md) gives two independent finite comparisons. One keeps the ungraded commutative algebra and the other only a two-step Lie quotient. The first places the problem in projective geometry. Ordinary balance and the embedding dimensions alone allow asymmetric examples arbitrarily nearby. We do not know whether any such example satisfies the full vertex algebra relations.

[Higher weights](Higher.md) tests the weight-twelve remainder. The first nonscalar action on primaries is at weight six. Its two eigenvalues differ by exactly four. The associated subspace already comes from pairs and its sign cannot move the generating space as required.

Independent AI reviewers recomputed the polynomial elimination, checked the distinction between primaries and their descendants, audited the two matrix contractions and challenged the perturbation argument. Review corrected a low-weight index in the written proof and clarified which part of a quotient isomorphism is intrinsic. These claims still need human review.

A list of possible energies for multiplication by one vector says little about whether a single algebra can realize that list in every direction. We set three tests that require simultaneous information about many products.

## 1. Try to change the algebra

**Challenge.** Infinitesimal perturbations already face a [rigidity argument](../../AxisMoments/RankIdentity.md). Try discrete changes, retaining all four ordered traces. A change of basis does not count.

**Outcome.** [Products of negative vectors](OddProducts.md) gives a reconstruction from the ordered inner products of the products in the negative space of a sign symmetry. It also tests simultaneous sign changes over a binary grading. Up to 32 labels these changes cannot turn a solution attaining the cubic maximum four into a four-law solution missing it. The 64-label extension has an extra mean condition. These calculations found no competing algebra. They assume a grading and cannot supply the first sign.

## 2. Look for a global reason for symmetry

**Challenge.** Discard the coordinates and the individual commutator outputs. Keep all linear dependencies between them. Determine whether this preserves enough information, then perturb the data to test whether simple dimension arguments could work.

**Outcome.** [Relations among commutators](Relations.md) proposes that their kernel determines the algebra up to isometric identification. Even an arbitrary real direct sum gives a sign if the spans of the mixed and unmixed outputs overlap in at most twelve dimensions. The missing step is to find such a splitting. A nearby family of projections retains the rank, positivity and row contraction but loses every independent commuting pair. These projections need not arise from multiplication. They rule out using the reduced data alone.

## 3. Recover information from the surrounding theory

**Challenge.** Start without the four trace laws or the dimension. Identify a consequence of positivity that can be checked with only a few grades. Test whether purported extra restrictions already follow from the table.

**Outcome.** The [main paper](../../Papers/Capacity.md) gives a sharp dimension inequality in the positive vertex algebra setting. The equality case explains all four laws. The [equality calculation](Equality.md) applies the published exceptional-VOA character equation and finds the first failure of the conformal design condition at weight twelve. A [finite-dimensional variant](Cubic.md) obtains the fourth trace from just the first three and two lower bounds.

[The weight-four commutant](Commuting.md) gives a conditional test for a coordinate at charge one. The first proposed weight-five sum of squares already follows from the four laws. Dropping the scalar row gives a false positive at every proper stress. Unitarity below charge one gives a quantitative gap for the physical theory. Whether that gap rules out any full four-law table is open.

## What would change the conclusion?

* Produce a second positive four-law table and distinguish it by an invariant, or derive a nontrivial stabilizer from the actual cubic. A balanced projection alone is too weak.
* The [weight-twelve remainder](Equality.md) acts as a scalar on every weight-two primary. The same argument rules out all primary projections of the summed diagonal pairs as a way of separating directions there. The [calculation through weight seven](Higher.md) now rules out the obvious spectral signs. A useful next target is a constraint on the relative placement of the symmetric and alternating pair spaces that fails for the perturbations of §7 of the projective paper.
* Identify an independent condition that excludes a strict inequality in (3). Maximizing the dimension by assumption cannot explain why a physical theory should do so.

## Checks and scope

Separate AI reviews reconstructed the low-weight Gram calculation, tested the ordered contractions and challenged the proposed controls. Review corrected a reversed pair of indices in the complex change of basis, strengthened the finite sign tests and improved the small-charge inequality. The addendum uses an external character equation. The sign and commutator results use the linked earlier project arguments. These classical arguments and computations have no human referee verdict or Lean verification.

From this directory run the following with Python 3 and assertions enabled. The last three checks use SymPy. The weight-five calculation uses graph routines one directory above.

~~~sh
python3 -B capacity.py
python3 -B equality.py
python3 -B verify.py
python3 -B relations.py
python3 -B grade5.py
python3 -B higher.py
python3 -B quadrics.py
python3 -B four_modes.py
python3 -B charge.py
python3 -B cubic.py
~~~

The checks verify exact coefficients, polynomial relations, finite enumerations and numerical inequalities. They do not enumerate all possible products or prove that the Moonshine example is unique.

[Research papers](../../Papers/README.md) · [Licenses and reuse](../../../LICENSING.md)
