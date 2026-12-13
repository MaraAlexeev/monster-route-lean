# Why the Monster? Thirteen questions from mathematics and physics

[Research handoff](../ResearchStatus.md) · [The proved route](../Question.md) · [Classical arguments](README.md) · [Reproduce the arithmetic](Notes/literature_checks.py)

**Literature survey and research proposals · 12 December 2026**

We can construct a theory called Moonshine whose symmetries form the Monster. We can even [follow a rotation](Notes/TwoDescriptions.md) that mixes states of quite different origins. The harder question is **what simple condition would require such a theory in the first place?**

The distinction matters. In the [project's specified class of constructions](../Question.md) the endpoint is determined. Outside that class, an arbitrary candidate could have the right numbers of states and different products between them. A physical explanation also needs a reason why a particular class of constructions or measurements is relevant.

Counting states tells us how many states there are at each energy. Symmetry traces can tell us how that number splits among different phases. Multiplication tells us how states interact. A proposed explanation has to reach this last level, since a symmetry of Moonshine must preserve those interactions.

### Where I would start

| If you work on | First question | Calculation to check |
|---|---|---|
| Algebra or conformal field theory | Can multiplication reveal a part of the theory that would otherwise require knowing a symmetry? | [Recovering the Potts energy operator and a failed optimization](Notes/OneRotation.md) |
| String theory | Which charge constraints survive when gravity is dynamical? | [A sharp comparison for the free index](Notes/NeutralCount.md) |
| Moonshine or K3 surfaces | Does an equality of products extend to an action on states? | [Five Mathieu examples and the obstruction at 23](Notes/MathieuCount.md) |
| Moduli of curves | Which sections of a line bundle can actually come from quantum fields? | [A conditional genus-20 calculation](Notes/Genus20Test.md) |

**Scope.** This is a selective survey of research papers, preprints and reviews. Each entry separates the source result from a question for this project. The four linked calculations are AI-generated classical work for human review. The [checks](Notes/literature_checks.py) cover arithmetic only. No new Lean verification or claim of priority is intended.

## I. Can we find a first symmetry?

Here a candidate means a strongly rational holomorphic vertex operator algebra of central charge 24 with no weight-one states, also called currents. Weight two is the first interesting space. It has 196,884 dimensions, a distinguished energy vector $\omega$ and a commutative multiplication. For arguments involving lengths or orthogonal projections we also assume a positive compact real form.

### 1. The three-state Potts model

[Volpato, Theorem 2](https://arxiv.org/pdf/2609.03043#page=10) gives a condition under which a cyclic symmetry produces a smaller algebra of fields called parafermions. At order three this is the three-state Potts algebra. [Honda, Kaidi and Orii](https://arxiv.org/abs/2605.10902) study the related physical operation in the known Monster theory under additional assumptions.

Suppose we have a real, anomaly-free order-three symmetry and a positive split cyclic theory. If the orbifold acquires currents, [reversing the construction](Notes/WindingGap.md#the-short-argument) leads back to Moonshine. If it stays currentless, the proposed [trace formula](Notes/OneRotation.md) recovers the Potts energy vector from the **fixed subspace alone**. Take an orthonormal basis of that space, square each element and add. After removing the energy direction, what remains determines the vector.

**Question.** Can closure under multiplication and the known trace identities force the same answer for a 66,150-dimensional subalgebra containing $\omega$, without assuming a symmetry? Test the two required equations $p^2=2p$ and $(p,p)=2/5$. These feed into the project's [conditional recognition argument](AxisMoments/TwoCharges.md). The obvious search by extremizing the length of the sum fails. Even in Moonshine the target is a [saddle](Notes/OneRotation.md#why-a-simple-optimization-fails). Existence of a suitable subalgebra is a separate open problem.

### 2. A Lie algebra from strings

By the no-ghost construction, candidates already give the same abstract Monster Lie algebra of physical states. [Driscoll-Spittler, Theorem 4.7](https://arxiv.org/pdf/2408.07597#page=17) expresses the bracket using vertex operators after making a choice of null direction. [Miyamoto, Theorem 1 and Proposition 19](https://arxiv.org/pdf/2312.02427#page=11) gives a much smaller comparison target. The Poisson quotient by $C_2$ stops at weight four, and an isomorphism preserving its products and form would suffice under his hypotheses.

**Question.** What additional information, beyond the abstract Lie bracket, survives if we retain the identifications of states coming from **both** null directions? First try to recover the symmetric weight-two product from mixed brackets and the pairing. If a change of identification preserves all proposed measurements while altering the recovered product, the proposed data are insufficient. Equal root multiplicities alone cannot settle this.

### 3. A test for irreducibility using graphs

Put the symmetric cubic $(xy,z)$ on the 196,883-dimensional primary space at each trivalent vertex of a graph. Join edges by contracting indices with the metric. Gluing two graphs with two free ends gives an entry of a matrix. [Regts, Theorem 1](https://arxiv.org/pdf/1106.6197#page=3) identifies its full rank with the dimension of invariant two-tensors for the orthogonal stabilizer of the cubic. Rank one would give absolute irreducibility for that stabilizer. Relating it to the full theory requires a lifting argument.

**Question.** Can a small set of relations reduce **every** two-ended graph to a scalar times the straight edge? [Morrison, Peters and Snyder](https://arxiv.org/abs/1501.06869) develop related methods for planar trivalent diagrams. Here the reductions must also handle crossings and remain valid inside larger diagrams. Try closing the relations under one more contraction before extending the [large finite bound](Notes/FirstOrbit.md). A [separate polynomial example](AxisMoments/RankTest.md) illustrates why a stable finite rank is poor evidence of eventual closure.

### 4. The extended E₈ diagram

[Lam, Yamada and Yamauchi](https://arxiv.org/abs/math/0403010) construct algebras by deleting nodes of the extended $E_8$ diagram. [Griess and Lam](https://arxiv.org/abs/1205.6017) relate specific pairs of Monster involutions to pairs of scaled $E_8$ lattices inside the Leech lattice. A useful comparison involves two involutions of class 2A commuting with a third of class 2B, with product in class 3A or 6A.

**Question.** Starting with pairs of Ising directions obtained in the [Potts reconstruction](AxisMoments/PottsRotations.md), can one recover the corresponding lattice configuration from products and inner products? Compute the common fixed space before assigning a class. The auxiliary order-six lattice twist in [the two descriptions](Notes/TwoDescriptions.md) and a 6A product in the Monster act on different objects. Order alone does not identify them.

## II. What can surfaces measure that counting states misses?

### 5. The first possible difference in genus 20

[Carpi and Codogni](https://arxiv.org/pdf/2605.26972#page=46) relate sewing surfaces to partition functions. Their proposed all-genus slope hypothesis faces a serious obstruction. [Bakker and Grushevsky's December preprint](https://arxiv.org/abs/2612.02343) gives slopes tending to zero. This concerns effective divisors of unrestricted weight. It supplies no example of two different weight-12 partition functions.

Assume the project's proposed comparisons through [genus 18](Notes/Genus18.md) and [genus 19](Notes/Genus19Proof.md) hold. Applying [Farkas and Popa, Theorem 1.1](https://people.math.harvard.edu/~mpopa/papers/panta.pdf#page=2) then forces agreement of paired one-point amplitudes through weight 23 at the splits $2+18$ through $9+11$, and through weight 20 at $10+10$. The exception comes from genus-ten curves on K3 surfaces.

**Question.** Can a weight-21 difference at $10+10$ satisfy the sewing rules when one side separates again into genera four and six? The [calculation](Notes/Genus20Test.md) gives two high orders of vanishing to test. This asks something more specific than whether a divisor of small slope exists.

### 6. Two boundary conditions instead of one

[Collier, Mazáč and Wang, §5.2](https://arxiv.org/pdf/2112.00750#page=61) show that at central charge 24, under their unitarity and consistency assumptions, a scalar bulk gap of at least four and boundary gap of at least two force boundary entropy factor $g=1$ and a unique annulus partition function $J$. But in the known Monster example different boundaries have that same self-comparison. The [mixed annulus in §4.7](https://arxiv.org/pdf/2112.00750#page=54) can distinguish them by a symmetry trace.

**Question.** Can consistency of amplitudes with changing boundary conditions force a second distinct boundary with the same gap? Start by asking which mixed amplitudes are allowed by positivity in the open channel and the two equal self-amplitudes. A construction that labels the second boundary by a Monster element at the outset would assume the symmetry we need.

### 7. Interfaces beyond cyclic orbifolds

[Möller and Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166#page=45) explain why a hypothetical second currentless candidate could not be reached from the known examples by successive cyclic orbifolds. They distinguish this from their broader, conjectural equivalence. [Volpato](https://arxiv.org/abs/2412.21141) constructs duality defects for known Moonshine symmetries. A defect can preserve some fields even when moving across it is not an invertible operation.

**Question.** Can the common fields of two descriptions be recovered without first specifying a group action? Look for an interface of small finite quantum dimension using only allowed spectra and consistency of products where lines meet. Check whether composing it with its reverse actually produces an invertible symmetry other than the identity. Finite dimension alone gives no such conclusion.

## III. Is there an independent physical reason to favor Moonshine?

The [circle argument](CircleAndMonster.md) tests certain excitations of a free string wrapped around a circle. These are BPS states, whose energy is fixed by their charges. If every such excitation of nonzero winding stays above a uniform positive energy as the radius varies, the two ends are Leech and Moonshine. Why impose that test? Three distinct questions arise. Does a measurement survive the physical constraints? Is the measurement special? Is there a reason to favor its largest value?

### 8. Strings that cancel the vacuum charge

In the free index of [Paquette, Persson and Volpato, §§3 and 5](https://arxiv.org/pdf/1601.05412#page=37), the vacuum carries winding. Extra strings can cancel it. [Seiberg, §6](https://arxiv.org/pdf/hep-th/0511220#page=12) discusses both momentum and winding constraints in a different two-dimensional model. [Harrison and collaborators](https://arxiv.org/abs/2107.03507) analyze BPS states and amplitudes in related factorized string theories.

Projecting the free product onto **both** zero total momentum and zero total winding gives a finite count in the family compared [here](Notes/NeutralCount.md). Among fixed-point-free, type-zero Leech twists of ground weight above one, inversion uniquely maximizes the unsigned count and the magnitude of the signed one. Inversion makes all 24 directions available at the cheapest winding. For any higher order, conjugate phases limit the first multiplicity to twelve.

**Question.** Does the interacting model actually impose both projections with these vacuum charges? Derive each constraint and account for the extra strings before interpreting the number. All twists compared already lead to Moonshine. This comparison can favor a presentation within that family. It cannot explain why the family is selected, and the simultaneous zero-charge condition is symmetric under swapping the charges.

### 9. Mathieu moonshine and the limits of a K3 interpretation

For Mathieu permutations of orders $p=3,5,7,11,23$ with the cycle shapes in the [calculation](Notes/MathieuCount.md), negating the permutation gives a Leech twist with only odd windings in the zero-momentum product. Write $\eta_f$ for the [Mathieu eta product of Cheng and Duncan](https://arxiv.org/pdf/1201.4140#page=2). The signed series including its vacuum becomes

$$
\left(\frac{\eta_f(\tau)}{\eta_f(2\tau)}\right)^{24}.
$$

Dividing by the doubled product simply cancels the even terms. This also gives examples besides inversion with no cancellation between signs. At $p=23$ the original permutation fixes only two directions, whereas a K3 symmetry preserving the full superconformal algebra and spectral flow [must fix four](https://arxiv.org/pdf/1106.4315#page=7).

**Question.** At order three or five, can we match traces of a second commuting symmetry computed from actual states in each theory? The [derivation and test](Notes/MathieuCount.md) explain why agreement of unrefined functions, even to every order, is insufficient.

### 10. A tower of light states at large distance

[Ooguri and Wang](https://arxiv.org/abs/2405.00674) relate a primary operator becoming light to infinite distance in the space of two-dimensional conformal field theories, with bounds on the decay rate. The dimension of such an operator and the energy of a physical string in the protected sector of the [circle test](Notes/WindingGap.md#the-spectrum-being-tested) are different measurements.

**Question.** At each end of the circle, which light worldsheet states survive the physical string conditions? Start with pure winding divisible by the twist order and zero momentum. The internal vacuum is allowed in the untwisted sector and the circle contribution becomes small. But the selected right-moving ground sector requires internal left weight one by level matching. An ordinary light tower can coexist with the protected gap. A distance argument must explain which states survive and why one end is distinguished.

### 11. Three appearances of 24 in anomaly calculations

[Johnson-Freyd](https://arxiv.org/abs/1707.08388) computes order 24 for the anomaly of the Monster action. [Tachikawa](https://arxiv.org/abs/2103.12211) discusses a different, gravitational anomaly valued modulo 24 for heterotic strings. [Lin and Pei, §3.2](https://arxiv.org/pdf/2112.10724#page=5) obtain a conditional divisibility constraint from topological modular forms. At central charge 24 the relevant divisor of the constant term is **12**. Both zero currents and 24 currents pass it.

**Question.** Can a version retaining the symmetry action distinguish the two [order-three anomaly types](Notes/DefectTest.md#the-cyclic-input-at-three) before a Monster action is assumed? First demand that it distinguish the twisted weight residues for a known anomalous action and a known anomaly-free one. A global class of order 24 does not assign order 24 to every restriction.

## IV. Two controlled comparisons in simpler settings

### 12. Universal optimality and sphere packing

[Cohn, Kumar, Miller, Radchenko and Viazovska](https://arxiv.org/abs/1902.05438) prove that the Leech lattice minimizes energy at fixed density simultaneously for every completely monotone potential of squared distance. [Hartman, Mazáč and Rastelli](https://arxiv.org/abs/1905.01319) connect a modular bootstrap problem with $U(1)^c$ currents to packing in dimension $2c$. In this dictionary 24 spatial dimensions correspond to $c=12$. The currentless $c=24$ question lies outside the direct correspondence.

**Question.** Is there a comparable inequality for a vector of twisted-sector partition functions? Start with one involution. Seek a linear combination of modular equations that is nonnegative on every allowed excitation and sharp for Leech inversion. It must allow the [coupled example with 2,048 ground states](Notes/TwistedGroundCount.md). Check the sign after a change of physical ensemble, since the [thermal order can reverse](Notes/ThermalSign.md#an-adversarial-calculation).

### 13. Small code theories with several descriptions

[Sammani and Sebbar](https://arxiv.org/abs/2610.30525) study 22 self-dual codes over the integers modulo four giving seven inequivalent theories in a particular family at $c=\bar c=6$. This is a small setting in which the same theory can have several presentations. The Monster project uses two presentations to [turn a simple phase into a mixing symmetry](Notes/TwoDescriptions.md).

**Question.** In the code examples, when does changing presentation actually enlarge the visible group? For two presentations of the same theory, construct an isomorphism, transport the phase symmetries and test whether they preserve the original decomposition of states. Compare with a change obtained by a coordinate relabeling. Two code descriptions alone do not imply an extra symmetry.

## Follow-up on 13 December

[Arithmetic tensor geometry](TensorGeometry.md) examines two recent OpenAI manuscripts separately from the original survey. It gives a proposed correction of a symmetry modulo 25, a comparison of tensor powers and a counterexample to using the square-zero condition alone.

## What to try first

**Can multiplication force a Potts energy vector without assuming a rotation?** This is the most direct mathematical question because it can be tested inside a single finite-dimensional algebra. The following order would avoid interpreting a successful recognition test as an existence proof.

1. Independently check the [one-point residue and real form](Notes/OneRotation.md#2-a-residue-reads-that-scalar-from-weight-two). A disagreement here changes the proposed formula.
2. Try to break the subalgebra criterion in the known Moonshine table. Seek a closed subspace of the proposed dimension containing $\omega$ whose sum of squares fails one of the two equations. A random subspace tests only dimension.
3. If the equations follow from closure and trace identities, isolate the weakest assumption on the subspace used in that proof. Then ask whether the full multiplication table always supplies one.

For physics, the priority is [deriving the two charge constraints](Notes/NeutralCount.md#the-physical-question). For geometry, it is [checking the exceptional middle split](Notes/Genus20Test.md#research-question) conditional on the earlier comparison. Each question can be investigated independently. A negative result in any one would narrow the search without undoing the proved route.
