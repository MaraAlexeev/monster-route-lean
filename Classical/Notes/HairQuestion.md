# Can cutting and rejoining circles reveal more than ordinary gravity probes?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Why gravity might require this, and what the tests rule out](HairWhy.md). At this first level, even 33 extra circles are insufficient to distinguish candidates by the stated criterion.

[New calculation of the first failure at higher energy](HairThreshold.md)

A quantum version of no hair needs to specify the observer. Here is the simplest question we have found. It has an exact mathematical answer in a model of the kind [Witten proposed](https://arxiv.org/abs/0706.3359). Its status as a law of gravity is open.

Give the observer one unknown state at weights $`(2,2)`$, the first excited level in each direction of motion. Suppose ordinary stress tensor measurements cannot distinguish it from a second possible state. Stress measures the response to changes of geometry.

Now supply extra copies of the **system**, each independently prepared in the uniform mixture at the same energy and spin. No internal label is supplied. Let the observer exchange semicircles in disjoint pairs, then permute whole circles. The observer measures the result by interference.

**Can the observer now tell the two possibilities apart?**

In Moonshine the answer is always **no**. In a different theory in the class it would sometimes be **yes**, conditional on two private mathematical arguments. Thus a no-hair law saying the extra circles can never help would force the Monster.

There is a sharp qualification. A second identical specimen of the unknown state can help even in Moonshine. The interactive example (additional notebook, QuantumHair.md) shows the difference. The result concerns one unknown input per coherent experiment, with repeated trials for estimating expectations.

## Why the extra one matters

In each direction of motion the first excited space has dimension 196,884. One state is the stress tensor itself. The other 196,883 are primary states. Ordinary stress measurements can tell whether a state belongs to the stress line or the primary space. They cannot distinguish directions within the primary space.

In precise terms take a unitary strongly rational holomorphic chiral theory of CFT type at central charge 24 with no weight-one currents and a compatible positive real form. Pair it with its conjugate. Let $`B=\mathbb C t\oplus P`$ denote the full chiral weight-two space with normalized stress state $`t`$. Work at weights $`(2,2)`$ on $`B\otimes\bar B`$. There are four sectors according as either direction is stress or primary.

All ordinary stress correlation functions on the cylinder depend only on the four sector probabilities. Indeed Virasoro modes preserve the vacuum representation and act identically on each copy of the weight-two highest-weight representation. They cannot connect the two types. Conversely $`L_{-2}L_2/12`$ is exactly the stress projector on $`B`$. Its partner on the other side and their product recover the probabilities. This identifies the reference measurements without using a proposed symmetry.

## Why an exchange measures multiplication

Consider a single exchange of semicircles between two copies. Divide its expectation by the vacuum answer before removing the common cutoff, using the conventional two-sheet replica prescription. Its matrix elements factor into a four-index chiral matrix $`M`$ and the conjugate matrix. Four indices are available because there are two incoming and two outgoing states.

The [calculation](HairStress.md) has a useful feature. See also the short proof by differentiation (additional notebook, HairDerivative.md). Summing over the second circle distinguishes the stress line. Putting the stress state into two opposite positions of $`M`$ gives the metric on the primary states up to a constant. Putting it in just one position gives the multiplication tensor up to another nonzero constant. The other entries follow from the same data.

Consequently the unitary changes of coordinates preserving $`M`$, modulo phase, are exactly the real group $`H`$ preserving the weight-two multiplication and form. Choose the phase by fixing $`t`$. In the known example $`H`$ is the [Monster](https://arxiv.org/abs/2508.01037).

## Why the tests detect every invariant splitting

The allowed experiment uses $`2n`$ circles. Exchange semicircles in disjoint pairs, then permute the whole circles in any order. Read the real interference signal normalized by the corresponding vacuum amplitude. All auxiliary inputs are independent uniform densities on the full band. No purification or record identifying them is available. The readout is the interference signal alone.

For a permutation $`\pi`$, put


```math
A=\operatorname{Tr}_{2,\ldots,2n}(\pi M^{\otimes n}).
```


The doubled response on the unknown slot is the Hermitian part of $`A\otimes\bar A`$, times the known normalization from uniform densities. The intermediate calculation uses chiral matrices. Only the full exchange is required physically.

If $`H`$ acts irreducibly on $`P`$, every $`A`$ is scalar on each of $`\mathbb C t`$ and $`P`$, with no mixing between them. This follows because $`A`$ commutes with $`H`$ and $`\dim P>1`$. The doubled signal then uses only the four probabilities already measured by stress.

Conversely the matrices $`A`$, along with the identity, span **every** matrix commuting with $`H`$. The short invariant-theory proof (additional notebook, OneUnknown.md) applies verbatim to $`B`$. In brief, a commuting matrix defines a function on the unitary orbit of $`M`$ by changing basis along with $`M`$. Approximate this function by polynomials and average to respect changes of basis. In finite dimension the possible values at $`M`$ already form a closed linear space. By Schur–Weyl duality the polynomial expressions simply match output indices to input indices. After leaving one input and output free, these are exactly the experiments above, or scalar matrices. This uses Hermiticity and symmetry under simultaneous exchange of the sheets.

If $`P`$ splits, projection onto a proper invariant piece commutes with $`H`$. At least one individual $`A`$ must therefore have nonscalar compression to $`P`$. On a normalized primary input $`x\otimes\bar x`$ the signal is proportional to


```math
|\langle x,Ax\rangle|^2.
```


It varies because the numerical range of a nonscalar compression is convex and contains more than one point. All those inputs have the same stress measurements. This proves the converse. The [independent check](HairQuestionReview.md) gives a second proof in which even the two separate chiral densities agree.

## How far this gets us

The proposed law is equivalent to irreducibility on $`P`$. The known Moonshine action has that property. Conversely our private [lifting argument](Finiteness.md) identifies $`H`$ with actual symmetries and gives finiteness. Irreducibility makes its order divisible by $`196883=47\cdot59\cdot71`$. Our [order-59 argument](Fifty-nine.md) would then identify the theory. Both private steps still merit human scrutiny.

There is an equivalent, purely geometric way to ask for exactly the same condition. Pair the two directions of motion as completely as possible. Among such pairings minimize entanglement across a semicircle. [The optimizing pairings form the group itself](HairStress.md). The proposed law holds precisely when a mixture of them can remove every left-right correlation except the unavoidable matching of stress with stress.

## The physical obstacle

In a single copy the Ward identities explain why stress measurements agree. Exchanging intervals changes which sheets are joined. A permutation of distinct sheets is outside the algebra of stress measurements just used. There is no derivation here of why the extra operations should preserve the original indistinguishability. Classical exterior uniqueness and agreement to leading semiclassical order do not give exact equality of these vacuum-normalized amplitudes.

The restriction to specified probes is consequential. Coherently exchanging left and right, if allowed, supplies a relative frame and can distinguish states even in Moonshine (additional notebook, OneUnknownReview.md). An apparatus calibrated to a particular primary can also distinguish states. Conversely forbidding comparisons across discrete charge sectors would weaken what the law asserts. The proposed selection rule is a concrete question for physics.

A [separate review](HairQuestionReview.md) checks this argument and gives a counterexample to a more general claim at charge 48. The boundary-state investigation (additional notebook, HairBoundary.md) tests another physical motivation.

These are private classical calculations with independent model checks. They neither prove a black-hole duality nor establish unrestricted uniqueness of Moonshine.
