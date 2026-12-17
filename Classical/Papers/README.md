# The Monster, Moonshine and the first symmetry

**15 December 2026 · AI-generated classical research papers for independent review**

*Plane entry · Original AI model unverified · Created 2026-12-15 · Last updated 2026-12-16 by GPT-6.3 Astra*

## What can we explain directly about the group?

**[Two moves from thirteen points](Flag.md)** starts with four marks on a circle. [One cube edge](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-edge) explains a sign constraint in the proposed matrix construction. In a separate argument [twelve paths meet at one point](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#antipode), giving a relation for the Bimonster. [Open questions](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#proposed-research-plan) · [Other arguments](../Calculations/Plane/FurtherReading.md) · [Conway’s Y](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [Calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [Reproduce the checks](../Calculations/Plane/README.md)

**[Three sign changes and the order of the Monster](Crayon.md)** gives the short simplicity argument and explains the orbit computation starting with the established matrix construction. [Replay both counts](../Calculations/Finite/README.md)

**[Thirteen points and fifteen primes](TwoMoves.md)** gives an arithmetic expression for the full order and a finite experiment with two generators. One change of marking breaks the proposed interpretation. [The marked curve and a smaller group](../Calculations/Finite/Incidence.md)

**[What can weight six distinguish?](ThroughSix.md)** The proposed comparison covers the full sixth Gram matrix and extends the consistency tests through eight. [The first five grades](ThroughFive.md) · [Which identities are tested?](Recursion.md)

## A sharp bound before assuming any symmetry

**[Why 196,883?](Capacity.md)** For a positive real vertex operator algebra of central charge 24 with no weight-one states, each weight-two primary basis element contributes the same amount to a unit vector. This gives a proposed upper bound of 196,883. At equality the four trace laws used in the papers below follow, with no group assumption. [Character and design at equality](../Calculations/Extremal/Equality.md) · [Three approaches and their limits](../Calculations/Extremal/README.md)

**[Four Casimirs and the equality case](FourModes.md)** derives a finite quotient supported through weight four and proves that every weak module splits into copies of the original algebra. It uses no assumption about the character. [Higher weights](../Calculations/Extremal/Higher.md) explains why the first spectral split at weight six does not supply an automorphism.

**[The Monster as the symmetry group of a projected Veronese variety](Quadrics.md)** gives two ways to recover the original product. One keeps only ordinary multiplication in the finite quotient. The other keeps only a two-step bracket. The last section constructs nearby geometric examples with no symmetries and explains what distinguishes the open problem.

## Can a second geometry satisfy every identity?

**A fixed table has at most one extension.** The [reconstruction test](Recursion.md) builds the states one weight at a time. A symmetry check on a bilinear form asks whether two descriptions of the same state give the same result. [Positivity from weight two](Positivity.md) explains why the sign of the inner product at high weight follows from one degree-six condition.

**Two restrictions on a competitor.** The [Jacobi argument](Jacobi.md) bounds the dimension of the space of infinitesimal changes in the alternating forms. The [separation estimate](Separation.md) concerns distinct solutions, however far apart. Even after any complex linear change of coordinates, their systems of quadrics must differ by at least 651 dimensions on each side. Neither result proves uniqueness.

## The first symmetry

Why should a multiplication law have any sign symmetry at all? One way to find out is to divide the total energy into two commuting parts. A state of total energy two then has a pair of energies $(h,2-h)$. Count the different values of $h$ strictly between zero and two.

**Two such values would suffice.** Under the four mixed trace laws this condition on some division is equivalent to the existence of a charge-half axis. The question is whether the laws force even one such division. Here $M$ is the maximum of $(x^2,x)$ on the unit sphere. A stress satisfies $e^2=2e$. Splits always use two nonzero stresses. The separately [verified route theorem](../../Illustrated/Paper.md#verification) concerns a specified family of constructions.

**What changes with three levels?** For any positive local maximum with exactly three interior energies, the [arithmetic calculation](ThreeEnergies.md) gives a single spectrum. The [product calculation](PottsFromTraces.md) then gives a direction with a strictly greater cubic value. A global maximum therefore has two levels or at least four. The [counterexamples to weaker tests](../Calculations/Three/Control.md) show why the distinction between local and global matters.

## Six starting points

| Paper | Main result and limitation |
|---|---|
| [Two energies and 496 axes](TwoEnergies.md) | Exactly two interior energies leave two possible spectra. Both give a sign symmetry. In one case, 496 axes form 31 disjoint sets of 16. Existence of the split remains open. |
| [Three interior energies](ThreeEnergies.md) | With a one-dimensional energy-two space, integrality forces the spectrum at charge $4/5$. A strict dimension bound applies at a maximum with four or more levels. |
| [From the Potts spectrum to three rotations](PottsFromTraces.md) | The spectrum forces a complex structure on 1,566 real dimensions, at least 4,861,405,836 charge-half axes and three commuting rotations. Whether such a stress must occur remains open. |
| [A boundary vanishing problem in genus twenty](Genus20.md) | A conditional argument for equality of the full partition sections through genus twenty. Review the ten-branch assertion on K3 surfaces, the covering pencils and the comparison in lower genus. |
| [The action on higher weights](PhysicalAction.md) | In an existing theory, multiplication at weight two determines the action on weight three and the primary compression at weight four. The calculation specifies which physical data have already entered the algebraic bounds. |
| [A global bound for the cubic](GlobalMaximum.md) | Two inequalities on the same products improve the upper bound on $8/M^2$ from $5.2$ to $5.178$. The target is $1/2$. |

![The 496 marked positions in a binary array of 32 rows and 32 columns. Each nonempty column contains a set of 16 orthogonal axes.](figures/binary-frames.svg)

The highlighted column is one decomposition of the same charge-eight stress. See [the proof of the partition](TwoEnergies.md) for the role of the chosen coordinates.

## Six related questions

1. [Can a curved path improve the search for a steep direction?](Antipodal.md) An optimal path from a point to its negative can be a semicircle. The squared path optimum satisfies $\tau^2>14/25$ in the trace setting.
2. [Why twenty-four?](Frames.md) Dimension gives a plane on which the cubic vanishes. Commutation would give 48 perpendicular peaks. A cycle of matrices passes many symmetry tests while missing that conclusion.
3. [What can commuting operators give?](Commuting.md) Their maximum independent count equals the maximum number of orthogonal stress pieces.
4. [Where could the first axis occur?](SingularSquares.md) The dimension of a determinant's real zero set would detect an axis. The upper bound does not establish attainment.
5. [What does the sharp commutator inequality detect?](CommutatorBound.md) Equality at one nonzero pair gives a subalgebra with its own unit.
6. [Can one recover an Ising vector from a tricritical vector?](Tricritical.md) In a positive holomorphic vertex operator algebra, a particular square recovers it.

## How to review or reuse the work

The [review guide](Review.md) identifies specific questions for specialists. Each article gives its own hypotheses. The [supporting calculations](../Calculations/README.md) contain proofs, arithmetic certificates, independent AI checks and failed approaches. The checks establish specific identities and bounds. A human assessment of the main proofs remains outstanding.

[Research handoff](../../ResearchStatus.md) · [Earlier investigations](../Discoveries.md) · [Licenses](../../LICENSING.md)
