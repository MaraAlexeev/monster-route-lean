# How long can the states remain indistinguishable?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**The number of circles matters.** With a uniform limit of 1 to 31 extra circles per trial, every candidate first fails at six. Only the unrestricted argument below gives the proposed selection. See [the finite bound](HairGravitySums.md) and [the physical question](HairWhy.md).

The strongest version of the no-hair idea fails even in Moonshine. The first failure has a definite energy. That suggests a more modest question with a sharp answer.

> How high in energy can one go before an exchange experiment reveals something about a state that measurements of the stress tensor could never reveal?

In the known Moonshine theory, the first failure is at **level six**. No theory in our class can postpone it longer. Under two further private mathematical arguments, every different theory would fail already at **level two**, the first excited level. Two independent calculations agree on the same-energy coefficient used for the upper bound. The argument still needs human review.

This gives a possible selection principle. Require the extra information to appear as late as consistency permits. That would select Moonshine. We do not yet have a reason why quantum gravity should impose that optimization.

## Use the same rule at every energy

Assume the unitary, strongly rational, current-free holomorphic theories at central charge 24, with compatible positive real form, paired with their conjugates. Compare levels $`h`$ in increasing order, always using the full shell of weights $`(h,h)`$, including descendants. This fixes energy and spin. We use all normalized input states in that shell, including comparisons across internal charge sectors.

In each trial there is one unknown input. Every other circle is independently in the uniform mixture on the very same shell. No internal direction, charge measurement, preparation record or second specimen of the unknown is supplied. Exchange semicircles within disjoint pairs. Then permute the whole circles and measure the real interference signal against doing nothing. Take the standard continuum ratio to the vacuum signal. Trials can be repeated to estimate the expectation.

Ask whether two inputs agreeing on **all ordinary stress correlations on one cylinder** can differ in any such signal. At the first failure the number of auxiliary circles needed may depend on the theory. For the failure at level six, one suffices.

## Why Moonshine passes through five

The first four nonvacuum Virasoro primary spaces in Moonshine are distinct irreducible representations of the Monster. In order of weight two through five their character indices are $`2,3,4,6`$ in the [Harada–Lang table](https://arxiv.org/pdf/q-alg/9412014#page=9). The vacuum is a fifth distinct representation. See also the multiplicity check (additional notebook, HairChargeReview.md).

At level $`h\le5`$ the chiral state space is therefore a sum of pieces


```math
P_k\otimes D_{k,h},
```


where $`P_k`$ is the primary representation of lowest weight $`k`$, and $`D_{k,h}`$ is the space of Virasoro descendants at $`h`$ in one copy of that representation's Virasoro module. Include the vacuum module. For $`h\le5`$ the group can distinguish all the different $`P_k`$ as representation types. Schur's lemma says that every operator invariant under this group is identity on each $`P_k`$ times an arbitrary matrix on its descendant space. This applies separately to both chiralities.

Stress measurements already determine all these matrices in expectation. Here are details of that familiar assertion. Within the finite shell the compressed sums of Virasoro words of total degree zero form a unital adjoint-closed algebra. On any one irreducible highest-weight module they act as all matrices on the level. Lower a descendant to the one-dimensional highest line by the adjoint of a creation word, then raise it to any descendant. Such operators span the rank-one matrices. Inequivalence between different lowest weights follows by lowering all the way to the smaller one. An appropriate word followed by its adjoint acts nontrivially on that tower and as zero on the other. The finite-dimensional double commutant theorem now gives the direct sum of the matrix algebras. Mode expectations are coefficients of ordinary ordered stress correlations. Products of the two chiral algebras give the full statement.

The exchange signal is invariant under the independent left and right Monster actions. Hence it cannot add a distinction at any of these levels. This conclusion is stronger than needed. It covers any invariant single-input observable in the stated band.

## Why every theory fails at six

Two weight-two primaries can combine into some weight-six primary directions. They cannot reach all of them. There are more weight-six primary directions than ordered pairs in any basis at level two. A short rational four-point argument proves that the coupling really is nonzero. No knowledge of the Monster is used.

In the [simpler calculation](HairSixth.md) the extra circle is mixed at level two. The response to a level-six direction depends on how strongly that direction couples back to pairs at level two. The difference survives for **every** proper arc.

To keep the experiment identical at every level, the reference must instead be the uniform mixture on the full level-six shell. Descendants now matter. [The same-energy calculation](HairSameEnergy.md) transports the signal using modular one-point traces and the stress commutation relations. At a semicircle the unaveraged chiral trace difference is multiplied by


```math
97927/32 ,
```


before the dimension of the new shell is divided out. Its being nonzero is what matters. The independent calculation (additional notebook, HairSameEnergyReview.md) reproduces the coefficient by a different method. The final two doubled inputs can even have identical separate chiral densities. The difference is in their correlations. The signal is extremely small. This is an exact theoretical distinction.

The independent calculation with variable reference energy (additional notebook, HairSixthReview.md) shows exactly what a single primary reference can detect. The buffered exchange argument (additional notebook, HairSubnet.md) studies a different operation under extra conformal-net assumptions and still needs review.

## Does the distinction survive at fixed charge?

There is already an answer at six if charge means the irreducible representation of the full independent left and right Monster groups. On one chiral side the weight-six primary space splits into two inequivalent irreducibles, each occurring once. The subspace reached by pairs of weight-two states is invariant, nonzero and proper. It must be one of these two pieces. In the doubled primary band each ordered pair of charges also occurs only once. Every invariant one-input measurement is scalar within each such piece by Schur’s lemma. Thus **fixing both charges removes the distinction at six**. The example with identical separate marginal densities differs in the joint distribution of the charges.

On chiral primary spaces the first repeated irreducibles occur at weight eleven, by the [published character decomposition](https://arxiv.org/pdf/q-alg/9412014#page=9) and its arithmetic check (additional notebook, HairChargeReview.md). This permits an invariant distinction within a fixed charge in principle. Whether the particular exchange experiment detects it requires further work. This statement concerns primary inputs, independent groups and their representation labels. A diagonal symmetry, a different physical charge prescription or inclusion of descendants changes the question.

[Witten’s proposal](https://arxiv.org/pdf/0706.3359#page=33) motivates interpreting suitable paired primaries as black-hole states. Treating the representation labels as observable discrete gauge charges in a gravity dual is an additional physical step. [Coleman, Preskill and Wilczek](https://arxiv.org/abs/hep-th/9201059) give examples of black-hole quantum hair associated with discrete charges in other models.

## Where uniqueness enters

The upper bound of six uses the candidate axioms and the continuum exchange prescription. The known example reaches six by its published representation theory. Neither step requires the private order-59 argument.

The exclusion of ties is a different matter. Already at level two, the [one-input proof](HairQuestion.md) shows that passing forces irreducibility of the weight-two primary representation under the table symmetries. The private [lifting](Finiteness.md) and [order-59](Fifty-nine.md) arguments would identify the theory as Moonshine. These need independent human scrutiny.

No black-hole duality or gravitational preference for delaying the first distinction follows here. This result concerns one specified family of boundary observables, at equal left and right weights. Including other probes, allowing additional specimens, or requiring identical discrete charges changes the question.
