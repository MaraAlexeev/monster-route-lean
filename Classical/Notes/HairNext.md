# What singles out Moonshine?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

For the latest results start with [the first return](HairFirstReturn.md) and the [current handoff](../README.md). The following account describes earlier routes.

**Start with [A continuously adjustable energy](HairMoving.md).** The proposed criterion needs just one continuously variable charge-one contribution to the total stress. In the smallest complete unitary chiral theories with no currents, this already appears to force Moonshine. See the [independent model review](HairArcAudit.md) and the [geometric interpretation of the symmetry group](HairDistances.md). Human verification remains open.

The shortest description of the group itself is now [The Monster from a list of triples](HairTriangles.md). There is also a [direct proof of rigidity](HairMetricRigidity.md) for the marked geometry. The [controls](HairGluingControl.md) explain why deriving the whole list from local conditions is still an open step here.

## The earlier question about directions

[Energy in every direction](HairFrame.md) starts with a stronger condition. Take a smallest complete unitary chiral theory with no currents. In how many dimensions can one resolve its energy into perpendicular components, with each direction contributing the same local stress tensor regardless of how the other axes are chosen?

Our proposed answer is 24, attained only by Moonshine. This approach needs no comparison with a second theory and no assumption about how many states to retain. It uses a strong condition on local energy. Whether physics requires that condition remains open. The proof is more involved than the question.

## An alternative starting from continuous symmetry

There is a familiar fact about finite groups. If a subgroup contains exactly half the elements, we can assign a plus sign to its members and a minus sign to everything else. The sign of a product is the product of the signs.

We found an analogue in which **half is only a limiting proportion, yet the multiplication rule is exact**. It gives a short route to the Monster.

## Why the Monster arises

Start with a complete chiral theory that has continuous symmetries. The states at energy one, called currents, generate those symmetries. Remove all the currents. Keep as many other states as possible, subject to retaining their full multiplication rules. Among the systems that attain the best possible fraction, take the smallest.

Why should there be a sharp limit? Choose a missing current with nonzero self-pairing. Adding one quantum of it takes every retained state to a discarded state. The operation is injective. Adjacent levels have nearly equal dimensions at high energy, so in the limit we can retain at most half. This is a loss of at least one bit in the logarithm of the state count.

**If we lose exactly one bit, retaining or discarding obeys the multiplication table of signs.** Two retained states multiply into the retained part. A retained and a discarded state multiply into the discarded part. The difficult conclusion is that two discarded states always multiply back into the retained part. It holds even at the lowest energies, although the count only concerns the highest.

This already explains why the Leech lattice enters. The bracket of two currents is itself a current and so has to be discarded. The sign rule says it has to be retained. It must therefore be zero. The smallest complete theory with nonzero commuting currents is the Leech lattice theory.

There are two ways to complete the retained part. One restores the currents. The other adds states beginning at energy two. These new states can mix with old ones under transformations that preserve multiplication. In 24 perpendicular directions one can perform the same rotation simultaneously. It permutes three families of states, and the products agree after a choice of normalization. The full group of such transformations is the Monster.

[Read the sign proof](HairSign.md) · [Read the independent report](HairSignReport.md) · [See the extra rotation](WhyNow.md) · [Check the multiplication](LeechReason.md)

Here the count is of independent states. The two signs refer to subspaces. A sum with components in both need not have a sign. The precise setting is strongly rational holomorphic vertex operator algebras of positive central charge. The retained part is a simple conformal subalgebra. We can now dispense with the earlier rationality and sector assumptions on that part. In a unitary setting closure under adjoints suffices. The proof uses existing small-charge classification, the known extensions and the classical identification of the full group. It explains why this extremal problem leads to the Monster. It leaves open whether every current-free holomorphic theory at charge 24 is Moonshine.

A [more speculative thermal extension](HairBeyondCurrents.md) asks whether retaining half forces a sign even when the starting theory has no currents at all. This needs additional analytic checks. The explanation above is independent of that extension.

## Could gravity require this answer?

Imagine measuring angular momentum on a circle and recording only whether the result is even or odd. In the proposed experiment, changing the shape of the surface that prepares the state changes the probabilities. There is a shape at which they agree exactly.

On the simplest surface all candidates give the same tie. Add holes. The interesting quantity is how far one must adjust the shape to restore the tie. In the setting of the proof, **a finite list of exact ties at Moonshine's settings would distinguish it from every rival in the class**. The list may be enormous. Exact equality also cannot be established by any fixed number of experimental trials.

The mathematics uses zeros of a holomorphic vacuum amplitude. The probability interpretation additionally requires unitary reflected sewing on the test surfaces. A general law that predicted the ties independently would be a reason to select Moonshine. We have no such law. Three obstacles matter.

* Ordinary reflection positivity does not enforce the required sign in a theory made from two different chiral halves. For two identical halves that sign is automatic.
* Even Moonshine rules out the proposed explanation using nonnegative annulus wavefunctions in one fixed configuration representation with rotations acting by permutations. In that model a tie would persist over an interval. The actual torus tie is isolated.
* Requiring spatial reflection to exchange the two full chiral algebras internally would already assume they are isomorphic.

[The finite test](HairScan.md) · [The geometry of the cancellation](HairVacuumReason.md) · [The rotation experiment](HairHalfTurn.md) · [Why parity is insufficient](HairParity.md)

## What can closed surfaces determine?

Carpi and Codogni ask whether a theory can be recovered from all its closed-surface partition functions. The answer depends on which theories are allowed. We use their full formal functions, including all sewing variables.

* **For two unitary theories** the [short reconstruction argument](HairBlindPartition.md) recovers the multiplication. This is the separate manuscript awaiting human review.
* **For one regular unitary reference** the [symmetry argument](HairInner.md) also permits complex competitors. It uses a result in [Han's preprint](https://arxiv.org/abs/2611.28814). When the reference has finite symmetry there is a proof independent of that result.
* **For Moonshine** a [finite genus bound](HairFiniteGenus.md) suffices. Closed pairings recover the multiplication at energy two, and [Dong, Griess and Lam](https://arxiv.org/pdf/math/0506321#page=2) identify the theory from that algebra and the other recovered data. The elementary bound is far too large to compute the functions in practice.
* **In the full generality of their conjecture** there is a [proposed counterexample](HairNonunitary.md). Switch on a bracket between three currents. Every nonzero strength gives an isomorphic algebra after rescaling. Each closed coefficient varies polynomially in the strength, so its constant value persists when the strength reaches zero. Yet the bracket has disappeared. One can [remove the currents and reach charge 24](HairZeroCurrents.md) while retaining a detectable difference in multiplication. Neither resulting theory is holomorphic, and only one is unitary.

The counterexample concerns [Conjecture 1.3 and the general finite question in the first preprint](https://arxiv.org/pdf/2605.26972v1#page=6). It is compatible with the positive result for the [special Moonshine question](https://arxiv.org/pdf/2605.26972v1#page=49).

## What most deserves human scrutiny?

For the directional argument, check the change of basis between three-field products in [the embedding proof](HairFrame.md) and the [trace that forces 4096 copies](HairEnergyExtension.md). For the counting argument, check the short finite-difference step in [the sign proof](HairSign.md). It converts an asymptotic count into exact multiplication. Then check [the counterexample](HairDeformationReview.md), particularly the invariant form through the degeneration. These conclusions rest on quite different arguments.

These are private classical research notes. The separate reviews are adversarial model checks. Human verification and priority are outstanding.
