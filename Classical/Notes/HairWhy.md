# Why should gravity delay the first observable difference?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

For the latest results, including a counterexample outside the unitary class, see [what singles out Moonshine?](HairNext.md).

**New results.** We can replace the exchange of intervals by [a single smooth reference](HairSmooth.md). A related argument may settle a conjecture on the Monster and partition functions (additional notebook, HairGeometry.md). See the [short proof](HairBlindPartition.md) and the test of the area argument (additional notebook, HairArea.md). The results need human review. The physical reason remains open.

Imagine two states with the same energy and spin. Suppose all ordinary stress tensor measurements on a cylinder give identical answers. These measure the response to changes in the metric. Could we tell them apart by changing how several copies of the system are joined?

In Moonshine the answer first becomes yes at level six. In our class of theories **every theory must give a difference by six**. Moonshine therefore delays detection as long as possible. The open question is why gravity should require that delay.

We found a geometric reason for much of the delay. We also found that this reason applies equally well to every candidate. Within the proposed experiment, it would take many copies of the system to distinguish Moonshine from any possible alternative.

## The experiment

Use one unknown state on a circle. Supply extra circles in the uniform mixture at the same energy and spin. Exchange semicircles in disjoint pairs, rearrange the circles and compare the result with doing nothing by interference. We allow repeated trials to measure the expectation. We use a vacuum normalization to compare signals as the short-distance cutoff is removed.

This is a particular test in a proposed boundary description of three-dimensional gravity. We assume a unitary, strongly rational holomorphic chiral theory of central charge 24, with a compatible positive real form, no weight-one states, and its conjugate. Level $`h`$ means the full band of weights $`(h,h)`$. The gravitational interpretation is conjectural. See [Witten's proposal](https://arxiv.org/abs/0706.3359) and [the exact question](HairQuestion.md).

## Why many measurements must agree

The following bounds apply even with perfect precision.

| Extra circles available in one trial | What follows for every candidate |
|---|---|
| From 1 through 31 | The first difference is at six. |
| Up to 33 | There is no difference at the first excited level, two. |
| No limit | There is a difference by six. One extra circle suffices at six. |

In particular, a difference at two would require **at least 35 extra circles**. The exchange uses an even total. We do not know whether 35 would suffice. We also know of no second theory in this class.

Here is the idea of the bound. Joining the circles gives a surface with two marked points, one for the incoming state and one for the outgoing state. More pairs allow more handles. Subtract everything the ordinary stress measurements already determine. Suppose some surface gives a nonzero remainder, and take the smallest possible number of handles for which this happens.

Pinch a handle until it closes. The vacuum contribution vanishes because it comes from a surface with one fewer handle. The next contribution vanishes because there are no weight-one states. The remainder therefore has at least a double zero at every such pinch.

When we vary the surface in a suitable family, geometry bounds the total number of zeros a nonzero answer can have, counted with multiplicity. For the first several energies and numbers of handles, the pinches alone exceed that bound. So the remainder must vanish. The work is in finding families for which the count is decisive and showing that they test enough surfaces.

See [the degree calculation](HairGravitySums.md) and its independent check (additional notebook, HairGenusAudit.md). The [level-six proof](HairThreshold.md) uses a different fact. Pairs of level-two excitations couple to some level-six directions, and there are too few pairs to reach them all. The difference survives averaging over the reference circle.

Even an unlimited supply of circles can be insufficient. Join small experiments one at a time, each inserted into a single connection. The same agreement persists however long the chain. The argument about joining experiments (additional notebook, HairJoined.md) explains what a first exception would have to look like.

## The most promising physical argument so far

An artificial cut is sometimes useful for defining a quantum measurement. A genuine change in topology has a physical effect of its own. It seems reasonable to ask whether the error from an artificial cut can be kept as small as the effect of adding a real handle of the same size.

There is a precise version in which this would work. Consider small circular cuts. Use a sum of boundary amplitudes, each with the least possible boundary entropy under the stated sewing assumptions. Compare the two effects in matched spin-zero primary states, after normalizing the vacuum. The handle calculation sets the accuracy scale independently of the Monster. In Moonshine the artificial cut can meet that scale. Under our separate mathematical recognition arguments, every alternative would leave a larger leading error.

**Why would that accuracy be compulsory?** Ordinary recovery of the original surface as the cut shrinks works for every candidate. Even if the goal is to measure the very small handle effect, one can combine observations at several nearby radii to cancel the leading errors. That procedure uses signed differences of measurements. A single physical boundary need not achieve the same accuracy. Requiring exact removal of every positive-weight primary signal goes too far even for Moonshine.

See the comparison (additional notebook, HairCut.md), the counterarguments (additional notebook, HairCutReview.md) and the annulus obstruction (additional notebook, HairAnnulus.md). The distinction between a cut in the boundary theory and a cut at a bulk horizon matters here. The related proposals of [Hung and Wong](https://arxiv.org/abs/1912.11201) and [Mertens, Simón and Wong](https://arxiv.org/abs/2210.14196) motivate the question.

Identifying the rim directly with a thermal horizon state also fails a mean energy test (additional notebook, HairHorizonLaw.md). A different argument from positivity (additional notebook, HairBulkLaw.md) would suffice under additional assumptions about the bulk. Its stronger version fails in Moonshine itself.

## What a physical explanation must still do

* **Specify the observer.** The distinction survives even when the unknown states have zero total charge under a simultaneous symmetry of the two chiral halves. Fixing both charges separately changes the question. See the neutral-state test (additional notebook, HairGravityCharge.md).
* **Justify exactness.** A particular strong requirement of exact quantum recovery from halves fails even in Moonshine. Approximate recovery alone does not settle an exact equality of amplitudes. See the recovery test (additional notebook, HairGravityInformation.md) and the independent check (additional notebook, HairInformationAudit.md).
* **Explain the dependence on energy.** A rule eliminating every contribution invisible when a handle pinches would also eliminate a required response at six. The next useful test is whether a bulk law constrains the first excited states on surfaces with arbitrarily many handles while allowing that response.

The distinction is important for the original question about the Monster. Geometry already explains why a large class of measurements adds no information. To select Moonshine by this route we still need a physical reason the agreement persists at the first excited level however complicated the joining becomes. The implication from that agreement to uniqueness uses the private [lifting](Finiteness.md) and [order-59](Fifty-nine.md) arguments. The finite bounds do not depend on either. These are private calculations with separate model reviews. Human verification remains open.
