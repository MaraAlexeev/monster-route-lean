# Mathematical companion to *The route to the Monster*

[Illustrated paper](Illustrated/Paper.md) · [Other approaches](Illustrated/Paper.md#alternatives) · [Final Lean theorem](QuietChecks/MonsterGoal.lean) · [Replay guide](QuietChecks/Replay.md)

These notes preserve the longer calculations and the development of the proof. The paper follows the shortest argument we found. Here one can see what the other arguments prove, where they stop, and which parts survived in the final proof.

For the later paper results see the [minimum product proof](Illustrated/Paper.md#product-cost) and the [classification of equality](Illustrated/Paper.md#niemeier).

**How to read the status reports.** The main theorem, including arbitrary detours, is proved in Lean. The [passage theorem](QuietChecks/Passage.lean) identifies every stop after the last departure from Leech. Earlier statements below are retained with the hypotheses they had at the time. A comparison described as missing in an earlier approach may have been bypassed entirely. For the final dependencies use the [verification record](QuietChecks/Replay.md).

## A guide to the calculations

| Question | Where to start |
|---|---|
| What precisely did we ask Lean to prove? | [The question](#the-mathematical-question) and [theorem index](#read-the-theorem) |
| Where do the 196,560 shortest vectors come from? | [Currents and charges](#why-the-leech-and-moonshine-numbers-appear) |
| How do the inner products determine coordinates? | [Reconstructing the Leech lattice](#recovering-the-coordinates) and [five dots](#why-five-dots-determine-24-coordinates) |
| What makes the inversion orbifold work? | [Fractional modes](#why-the-fractional-move-works) and [rationality](#why-moonshine-is-rational-and-holomorphic) |
| Why does the order bound equal 30? | [Lie coordinates](#putting-a-periodic-symmetry-in-lie-coordinates) and [the sharp bound](#why-the-first-number-is-30) |
| Can finite calculations identify the next algebra? | [The possible orders](#how-many-symmetries-remain-to-consider), [twisted weights](#reading-the-twisted-weights-from-24-angles) and [how much multiplication suffices](#how-little-of-the-multiplication-would-identify-moonshine) |
| What did the direct approach establish? | [Odd Leech moves](#a-shared-algebra-for-odd-leech-turns) and [the three-row comparison](ChargedSectors.md#why-every-order-two-move-has-a-reverse) |
| Which arguments does the final theorem use? | [Scope and alternatives](#scope-and-alternative-proofs) and [the joint Lean checks](QuietChecks/README.md) |

The [earlier illustrated PDF](Illustrated/The-Route-to-the-Monster.pdf) records an intermediate stage. Its progress report predates completion. The [original README](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/README.md) is preserved with the proof release.

## Why should the Monster turn up?

Turn a circle through any angle and it still looks the same. Turn a square and you have just four choices of angle. Both shapes have symmetry. Only the circle lets you move continuously through symmetries.

Imagine playing a similar game with a much richer object. It has pieces arranged in layers, and rules for multiplying the pieces. A symmetry has to respect **every** multiplication. At each turn you rebuild the object using one of its symmetries. Can you make the continuous motions disappear? And if you succeed, how much symmetry can remain?

One astonishing candidate is the Monster, a finite group whose size takes 54 digits to write. [Robert Griess constructed it in 1982](https://doi.org/10.1007/BF01389186). [Frenkel, Lepowsky and Meurman](https://portal.research.lu.se/en/publications/vertex-operator-algebras-and-the-monster/) gave it a home in a layered algebra called Moonshine. Our question is whether simple starting pieces and a precise rule for rebuilding them can **force** that destination.

**Three copies. Two moves.** Lean has checked that starting with three copies of the eight-dimensional pattern called E₈, two moves can take us to Moonshine. One or two copies can never do it, even with unlimited moves. With three copies, one move is impossible.

There is even a smallest pair of turns. Count how many repetitions of a symmetry it takes to get back to the identity. This number is its order. On any successful two-move route from three copies, the first order must be at least **30** and the second at least **2**. One route achieves both numbers together.

Here is the surprise. Even if you take a long detour and end at some other candidate for finite symmetry, look back to the last stage whose first layer above the vacuum is occupied. The pieces in that layer are called currents. They generate continuous motions. Hidden in the multiplication at that stage is the answer to a problem about touching balls in 24 dimensions. You can recover all 196,560 directions of contact, including their angles. You can even recover the entire Leech lattice that gives rise to them.

**Even a detour cannot change the destination.** Start with three copies and make any finite sequence of the allowed moves. If you end with only finitely many symmetries, you have reached Moonshine, possibly with its pieces renamed. Every multiplication agrees under that renaming. The full group of symmetries is the Monster.

[The last departure from Leech](QuietChecks/Passage.lean) tells us even more. Every stop after it is already Moonshine, up to the same notion of isomorphism. See the [independent AI review and revisions](Review.md).

The interesting point is what you asked for at the outset. You only asked that the number of symmetries be finite. You never specified its size, its generators or even a single element of the Monster. Within these rules, all of that symmetry is forced.

**What Lean proved.** [One theorem](QuietChecks/MonsterGoal.lean) joins the optimal route, the uniqueness result for paths of any length from three copies and the identification of the full group with the specified rational Monster model. Both final axiom reports contain only propositional extensionality, classical choice and quotient soundness. The [separate spherical theorem](Spherical/Uniqueness.lean) addresses uniqueness of the touching directions.

**Historical notes.** The examples below describe earlier stages of the investigation. Questions described there as open may now be settled. See the [final theorem](QuietChecks/MonsterGoal.lean) for the current result.

There is a useful surprise even on the longer routes. A turn of order 30 can split an algebra into 30 parts. One might expect to have to match a multiplication table with hundreds of combinations of parts. Lean proves that it suffices to match the fixed part and see how it acts on **one** well-chosen part. The rest of the multiplication is then forced up to a change of coordinates.

**Where could a different answer first appear?** After that last Leech stage, look for the first destination different from Moonshine. The step just before it must start at Leech or Moonshine. Lean proves that even if we allow every possible turn at either starting point, there are only finitely many destinations without currents, up to renaming. We know one member of this finite set. Finiteness alone left uniqueness open. The [prime and reflection argument](Illustrated/Paper.md#conclusion) now proves it.

**One turn, one destination.** At any stage, choose the exact symmetry to use. There appears to be another choice, namely which twisted pieces to build from it. Lean proves that whenever the move is possible, all successful builders must agree on the result, down to the multiplication. This works even if continuous symmetries survive. At the Leech stage we can also change the generator. Think of a regular pentagon, where turns through one corner and through two corners generate the same five rotations. The puzzle is whether genuinely different groups of turns can lead to different destinations without currents.

**Five primes.** Imagine setting 24 clocks, one for each direction in the Leech theory. Each hand turns through its own fraction of a circle. Those fractions tell you exactly which energy levels will be occupied in the new twisted piece. If the hands all return together for the first time after a prime number of turns, only **2, 3, 5, 7 or 13** can lead to a theory without currents. The reason is that the nontrivial fractions have to occur equally often, and there are only 24 clocks to share between them.

**Why the touching balls matter again.** Could the new energies start below level one and jump right over it? The [angles between touching directions](Energy/README.md) rule that out. They tell us something more. Measure time in the smallest ticks of the combined clock. On any Leech turn that removes the currents, one of the 24 hands moves exactly one tick at a time. The new energies start between one and five ticks above level one, and **every tick from then on is occupied**. In particular there is always something to compare at level two.

**A way back.** Moonshine remembers which pieces were added in the last step of its construction. It has a symmetry that changes the signs of just those pieces. Lean now constructs a move using that symmetry. It brings back the continuous motions and takes you to Leech. A small cubic equation helps show that every move using that symmetry lands there. We can also recognize the symmetry from the journey. Every symmetry of order two that takes Moonshine to Leech is the same sign change in different coordinates.

**How much do we have to check?** Each theory has infinitely many layers. Yet there is a single finite stopping point that works for every candidate. Match the pieces in the first few layers and check certain entries of their multiplication tables. If they agree far enough, the laws of multiplication force the match to extend forever. We have proved the stopping point exists. Finding the matches was the remaining task on this approach. The final proof uses a different comparison.

<details>
<summary>Why is counting the pieces at the destination insufficient?</summary>

Put four marks on a sheet of paper. They might be the corners of a square, or they might lie on a straight line. The count is the same, yet the possible rotations are different. In this problem we know the count in every layer of a possible destination. The multiplication plays the role of the arrangement. To identify the symmetry group we need to understand which multiplications are possible.

</details>

**How the published mathematics fits together.** The [paper proof](PaperProof.md) gives a short literature argument and explains the prime construction behind the Lean proof. [Why one sector is enough](Comparison.md) records an earlier approach.

**Why the mirror matters.** Suppose we can build Moonshine again starting from Moonshine itself. The old and new constructions have a part in common. Surely we can start the comparison by matching each shared piece to itself? [Lean proves this is impossible](Branches.md). Even if the two theories are identical up to renaming, every identification has to move some of those pieces.

**How many pieces are there?** Imagine putting the energies of a twist on a clock, with one whole unit taking you once around the dial. A symmetry of order $N$ allows $N$ positions relative to the bottom. [Every position occurs](Branches.md#how-many-pieces-are-there). Choose any nonzero vector at a position. The shared algebra alone can reach the entire piece at that position from that vector. What happens for a power of the symmetry? Two pieces can now share a clock position. [Measuring the phase](Branches.md#when-two-positions-on-the-clock-coincide) distinguishes them. Lean proves the full decomposition for each nonidentity power used in a move.

**Can we multiply them?** [The square of sectors](ChargedSectors.md) constructs a product of opposite rows and computes both singular terms on a special pair. The pair now lives in [an explicit space](ChargedSectors.md#a-space-in-which-to-put-the-products) with two families of oscillators. Extending this product and the known actions to compatible fields on that whole space would give the Moonshine reflection.

**How to make the multiplications agree.** Imagine walking east or north on squared paper. If both ways around each little square agree, can you choose the multiplication constants consistently, even when the labels repeat? [The gluing argument](Gluing.md) explains how Lean turns this observation into an algebra in which the mirror works. The individual operations used to build it still have to be found in the required cases.

**How can one turn determine so much?** [What survives at high temperature](Traces.md) starts with a way of adding up round trips. Taking a limit makes the equations forget which symmetry we used. That lets us prove uniqueness for each one.

**Can counting the old pieces tell us where the new ones begin?** [Reading a symmetry at two temperatures](Temperature.md) explains how equations for a family of traces pick out the rate of change of the McKay–Thompson series. Lean proves the change of periods that links this rate to the first twisted energy. A cancellation between neighboring rows handles a delicate infinite sum.

**Can we tell when the continuous motions will come back?** A clock with two hands might repeat every six ticks because one hand repeats every two ticks and the other every three. Neither hand needs six ticks. [Why this cannot happen in the Leech lattice](Energy/Return.md) gives us a shortcut. For any allowed move from Moonshine, we can detect a return to Leech by looking in just the first new sector. [A finite collection of equations](Traces.md#can-we-hear-the-whole-sequence) tells us whether that sector contains a current. There is now an equivalent test using just the original counting function.

**Turn the rectangle sideways.** The count depends on the proportions of a rectangle. Exchange its height and width. If the result agrees exactly with a rescaling of the old count by the order of the symmetry, continuous symmetry stays absent. If the identity fails, the move returns to Leech. When it holds, the same count gives the sizes of **every** level of the first twisted space relative to its bottom level. [The proof](Temperature.md#when-does-a-move-return-to-leech) explains why a possible half-period shift matters.

## The mathematical question

Start with copies of the E₈ lattice theory. At each move, choose a cyclic symmetry, keep the states it fixes and extend the theory using twisted states. How soon can all the continuous symmetries disappear, leaving a finite group?

A shortest route is

```
three copies of E₈  ── order 30 ──▶  Leech  ── order 2 ──▶  Moonshine
```

**Both arrows and all the minima are proved.** [The sharp route theorem](VOAProof/OptimalRoute.lean) has no remaining hypotheses. Lean checks the cyclic constructions and verifies that all three theories qualify under the precise rules below.

**The numbers are forced as lower bounds.** One or two copies can never reach a finite automorphism group, however many moves are allowed. With three copies, one move cannot suffice. In every successful two-move walk from three copies, the first symmetry has order at least 30 and the second has order at least 2. The displayed walk attains both bounds together.

**Every successful route from three copies passes through the Leech theory.** Follow the route to the last point with weight-one states, called currents. Lean identifies that point with the concrete Leech vertex operator algebra, preserving every product and the conformal vector. This holds even for routes with detours. Every subsequent point has the graded dimensions of Moonshine.

**Why Moonshine qualifies.** The crucial calculation is that its Zhu algebra has dimension one. Lean proves this by comparing two averages of products, one over the shortest Leech directions and one over pairs of oscillators. This gives admissible rationality and holomorphicity. Simplicity, self-duality and C₂-cofiniteness were proved separately.

**The Leech lattice is forced.** Lean constructs a lattice from the charges of that last theory and proves it is isometric to the Leech lattice. In particular its **196,560 shortest vectors** are arranged in exactly the Leech kissing configuration. The proof recovers a coordinate system, then a binary code, then the whole lattice.

A way to picture the surprise is to imagine placing balls around one central ball, all the same size. The contact points give directions. In 24 dimensions the Leech lattice gives 196,560 such directions. Here they emerge from the multiplication of states in a theory of symmetry. A small part of the proof comes down to drawing pentagons on five dots.

Where does that number come from? At weight two there are 196,884 dimensions. Oscillations of the currents account for 24 + 300 of them. This leaves 196,560 dimensions. Counting dimensions alone would allow several states to have the same charge. The vertex product pairs opposite charges and lets us separate them. Lean constructs a basis with one ground state of each shortest charge.

**Uniqueness at the minimum.** [The destination theorem](VOAProof/InversionUnique.lean) proves more than uniqueness at (30, 2). The first order can be arbitrary. As long as the second order is two, any successful two-move walk from three copies passes through Leech and ends at Moonshine. The statement identifies the theories up to conformal isomorphism. It does not assert uniqueness of the individual automorphisms. Identifying the resulting group with an independent rational Monster model uses a separate build.

## Read the theorem

For the completed result start with [MonsterGoal](QuietChecks/MonsterGoal.lean) and [Passage](QuietChecks/Passage.lean). The index below describes earlier declarations. Its hypotheses apply to those declarations individually.

[CanonicalRoute.lean](VOAProof/CanonicalRoute.lean) defines the full goal. [MonsterGoal.lean](QuietChecks/MonsterGoal.lean) proves it with the rational Monster group. It also proves the conjunction with the sharper optimization statement. The table below records intermediate results and the assumptions of older approaches. The final proof has no outstanding hypotheses.

| Lean result | What it says | Additional inputs |
|---|---|---|
| `lower_bounds` | At least three copies, and at least two steps at three copies | None |
| `common_passage` | Given one successful walk from three copies, every such walk has the same last theory with currents | None |
| `abelian_unique` | Any two qualifying theories at central charge 24 with 24 commuting currents are conformally isomorphic | None |
| `forced_leech` | Identifies the common point with the concrete Leech theory | None |
| `initial_good`, `leech_good` in [RouteMembers](VOAProof/RouteMembers.lean) | Every E₈ power and the concrete Leech theory belong to the graph | None |
| `plus_cofinite`, `moon_cofinite` in [RouteMembers](VOAProof/RouteMembers.lean) | The fixed algebra of Leech inversion and Moonshine are both C₂-cofinite | None |
| `moon_dimension`, `moon_two`, `moon_good` in [MoonAttainment](VOAProof/MoonAttainment.lean) | The Zhu algebra has dimension one, the weight-two classes vanish, and Moonshine qualifies | None |
| `jacobi`, `shift_sectors` in [ShiftJacobi](VOAProof/ShiftJacobi.lean) | The fractional fields satisfy twisted Jacobi and give all the required sectors | None |
| `first_edge`, `both_constructions` in [ConstructedMoves](VOAProof/ConstructedMoves.lean) | The order-30 edge belongs to the graph. Both cyclic constructions satisfy the sector rule | None |
| `classify_currents` | At charge 24 a member has semisimple currents, is Leech, or has no currents | None |
| `middle_leech` | In any two-step solution from three copies, the middle theory is Leech | None |
| `two_step_plus` and [QuietInversion](VOAProof/QuietInversion.lean) | If the second move has order two, its symmetry is conjugate to inversion and the endpoint contains the same fixed algebra as Moonshine | None |
| `forced_passage` | Locates the last theory with currents on every recorded route, with the graded dimensions described above | None |
| `middle_structure`, `two_step_profiles` | In two moves that theory must be the middle one | None |
| `Frame.lattice_geometry` in [ChargeLattice](VOAProof/ChargeLattice.lean) | Constructs the rank-24 lattice and counts its shortest vectors | None in the 24-dimensional abelian case at charge 24 |
| `Frame.shell_basis` in [Shell24](VOAProof/Shell24.lean) | The shortest charges index a simultaneous eigenbasis of the weight-two ground space | Same setting |
| `leech_unique`, `kissing_unique` in [LeechUnique](VOAProof/LeechUnique.lean) | The whole lattice and its shortest configuration are unique | Rank 24, even, integral, positive definite, minimum at least four, 196,560 vectors of squared length four |
| `Frame.leech_isometry` | Identifies the charge lattice with the concrete Leech lattice used by LeanVOA | None in the 24-dimensional abelian case at charge 24 |
| `endpoint_character` | Every finite endpoint at three copies has the full Moonshine character | None |
| `character_first_order` | For a lattice character followed by one more move to finite symmetry, the first order is at least 30 | None |
| `constructed_chain` in [Endpoint](VOAProof/Endpoint.lean) | Both fixed algebras embed, with the specified orders and dual fixed spaces. Moonshine has finite symmetry | None |
| `inversion_cyclic` in [InversionEdge](VOAProof/InversionEdge.lean) | The second construction satisfies the twisted-sector rule | None |
| `exact_character_minimum` in [Characters](VOAProof/Characters.lean) | Among lattice characters with the Leech fixed-algebra embedding, 30 is the minimum | None |
| `shortest_walk` in [MoonAttainment](VOAProof/MoonAttainment.lean) | Three copies and two moves suffice. Among solutions beginning with a lattice character, (30, 2) is componentwise least | None |
| `trace_iff_dimension` in [TraceRoute](VOAProof/TraceRoute.lean) | The energy trace vanishes exactly when Moonshine’s Zhu algebra has dimension one | None |
| `difference_zero` in [ShellAverage](VOAProof/ShellAverage.lean) | The two orbit averages agree after the conformal correction, in every weight | None |
| `shell_equations` in [CompareShell](VOAProof/CompareShell.lean) | All three Leech identities | None |
| `sixth_membership`, `trace_zero` in [MoonAttainment](VOAProof/MoonAttainment.lean) | The weight-six relation holds and the energy trace vanishes | None |
| `second_edge` in [MoonAttainment](VOAProof/MoonAttainment.lean) | Inversion gives an edge from Leech to Moonshine | None |
| `finite_reduction`, `finite_orders` in [FiniteSources](VOAProof/FiniteSources.lean) | Finitely many source symmetries suffice for local recognition. Their possible orders form a finite set | None |
| `FixedCopy.compare` in [OneIntertwiner](VOAProof/OneIntertwiner.lean) | A fixed algebra and one primitive sector determine a simple self-dual cyclic extension under the stated hypotheses | None beyond the comparison data |
| `generator_reduction` in [GeneratorTest](VOAProof/GeneratorTest.lean) | Local recognition is equivalent to placing the integral part of each realized generator twist in Moonshine | None |
| `finite_candidates`, `candidates_eq` in [FiniteTargets](VOAProof/FiniteTargets.lean) | The set of current-free successors of Leech and Moonshine is finite. Local recognition holds exactly when this set is a singleton | None |
| `spectrum` in [ExactSpectrum](VOAProof/ExactSpectrum.lean) | All occupied weights of a fixed-point-free twist in the abelian rank-24 case | An eigenframe and a lowest weight on the fractional grid |
| `leech_spectrum` in [LeechEnergy](VOAProof/LeechEnergy.lean) | Every current-free Leech move passes the rotation test. The energy bound is sharp exactly at order two | None |
| `prime_reduction`, `prime_levels` in [PrimeEnergy](VOAProof/PrimeEnergy.lean) and [PrimeLevels](VOAProof/PrimeLevels.lean) | Five possible prime orders. The eligible generator twist has every level strictly above one on the fractional grid and no others | None |
| `classify` in [OddOrders](VOAProof/OddOrders.lean) | Each possible odd order has a single candidate current spectrum and twist weight $1+1/n$. |
| `reading_reduction` in [CoefficientRoute](VOAProof/CoefficientRoute.lean) | Recognition is equivalent to matching a single matrix coefficient as a function of the fixed state. In the prime Leech cases one can work at weight two | None |
| `quartic_bound`, `quiet_angles` in [QuarticBound](VOAProof/QuarticBound.lean) and [AngleObstruction](VOAProof/AngleObstruction.lean) | A fourth-degree trace inequality holds for every signed power of the lattice turn | None |
| `consecutive`, `integral_levels` in [GridRoute](VOAProof/GridRoute.lean) | For a current-free Leech move, the order is at most 78. The generator twist starts one to five ticks above one and has no subsequent gaps | None |
| `frame_condition` in [FrameCondition](VOAProof/FrameCondition.lean) | The lattice symmetry satisfies the fixed-point, positivity and integrality conditions in frame shape notation | None |
| `grid_iff` in [GridRoute](VOAProof/GridRoute.lean) | Exact remaining comparisons. A weight-two vector suffices on the Leech side | None for the equivalence |
| `finite_classification`, `moon_cutoff` in [FiniteTraces](VOAProof/FiniteTraces.lean) | A finite vector of normalized traces distinguishes the irreducible twists of any one symmetry. Only finitely many such vectors occur for a fixed turn | None |
| `unique_twist` in [UniqueTwist](VOAProof/UniqueTwist.lean) | For one symmetry and period, any two irreducible lowest twists agree | Nonzero vacuum, $C_2$-cofiniteness and one-dimensional Zhu algebra |
| `one_turn` in [OneTurn](VOAProof/OneTurn.lean) | Throughout the graph, any two moves using the same source symmetry have the same destination | None beyond the move and membership rules |
| `energy_iff` in [EnergyReading](VOAProof/EnergyReading.lean) | A finite test using the original algebra and symmetry characterizes the lowest energy | A lowest irreducible twist exists at the specified period |
| `cold_solutions` and `cold_energy` in [NumericalExistence](VOAProof/NumericalExistence.lean) and [ColdReading](VOAProof/ColdReading.lean) | At sufficiently low temperature the numerical equations have a unique solution normalized at the vacuum. Its energy reading tends to the lowest weight | A lowest irreducible twist exists at the specified period |
| `level_iff` in [CharacterTest](VOAProof/CharacterTest.lean) | Finite equations determine each level dimension relative to the lowest one | A lowest irreducible twist exists at the specified period |
| `moon_trace` in [TwiningTrace](VOAProof/TwiningTrace.lean) | Inserting a Moonshine symmetry in the vacuum trace gives exactly LeanVOA’s shifted McKay–Thompson series | None |
| `hot_trace` in [HotTrace](VOAProof/HotTrace.lean) | Along a sequence of high temperatures, finite equations force the logarithmic derivative of the actual character | Strong rationality, holomorphicity and finite order |
| `lowest_from_insertion` in [ReadSlope](VOAProof/ReadSlope.lean) | The transformed logarithmic derivative reads the lowest twisted energy along a sequence. Includes the change of periods | Strongly rational holomorphic source at central charge 24, finite order and a lowest irreducible twist |
| `exact_spacing` in [ExactSpacing](VOAProof/ExactSpacing.lean) | The occupied levels above a nonzero lowest weight cannot all be multiples of a larger step than $1/N$ | Strong rationality, exact order $N$ and a lowest irreducible twist |
| `character_comparison` in [ReadCharacter](VOAProof/ReadCharacter.lean) | The transformed energy ratio determines every relative level dimension | A convergent representation of that ratio on the twist grid, with the specified energy coefficients |
| `weight_from_cusp` in [MoonCusp](VOAProof/MoonCusp.lean) | The first twist of a realized quiet Moonshine move has weight $1-1/N$ | The ordinary McKay–Thompson function does not tend to zero at cusp zero. A zero anywhere inside the upper half-plane also suffices |
| `zero_level` in [LevelMoon](VOAProof/LevelMoon.lean) | Vanishing at cusp zero forces invariance under $\Gamma_0(N)$, where $N$ is the actual order of the symmetry | A realized Moonshine move and the hypothesized zero |
| `every_pole` and `simple_poles` in [SimplePoles](VOAProof/SimplePoles.lean) | The order of each power times its exponential growth rate is bounded by the reduced denominator at every finite rational cusp. Under the hypothesized zero all poles of the original function are simple and occur only at exact divisors | A realized Moonshine move. Only the second conclusion needs the zero hypothesis |
| `standard_phase` and `four_dvd` in [HalfPhase](VOAProof/HalfPhase.lean), `even_poles` in [EvenPoles](VOAProof/EvenPoles.lean) | In standard coordinates the shift is a half integer. A nonintegral shift forces four to divide that denominator and two to divide every pole denominator | A realized Moonshine move and the hypothesized zero |
| `unshifted` in [NoHalf](VOAProof/NoHalf.lean) | Every standard pole gives the ordinary Atkin–Lehner symmetry. The half translation is impossible | A realized Moonshine move and the hypothesized zero |
| `no_zero` and `fricke_weight` in [NoZero](VOAProof/NoZero.lean) | The cusp obstruction is impossible. The first twist has weight $1-1/N$ whenever it contains no current | A realized Moonshine move. The weight statement also assumes the absence of a current |
| `leech_iff_nonfricke` in [FrickeLaw](VOAProof/FrickeLaw.lean) | Return to Leech is equivalent to failure of the Fricke functional equation at the actual order | A move from Moonshine |
| `fricke_dimensions` in [FrickeLaw](VOAProof/FrickeLaw.lean) | Every twisted dimension divided by the bottom dimension equals the corresponding ordinary trace | The Fricke equation and a lowest irreducible twist |
| `detects` in [BranchDetection](VOAProof/BranchDetection.lean) | One nonzero normalized matrix coefficient on the fixed algebra determines the twisting power as an automorphism | Simple source, twists by powers of a common finite-order symmetry |
| `move_does_not_extend` and `reflection_does_not_extend` in [Nonextension](VOAProof/Nonextension.lean) | The shared embedding cannot extend across the original theory. The symmetry produced by reflection cannot come from a symmetry of the original theory | A move from a simple source, or the indicated reflection data for a nonidentity twist |
| `generator_sectors` and `inequivalent` in [GeneratorSectors](VOAProof/GeneratorSectors.lean) | The first twist splits into exactly $N$ nonzero, inequivalent simple pieces over the fixed algebra | Strongly rational source, symmetry of order $N$, irreducible lowest twist |
| `sector_row` in [PowerSectors](VOAProof/PowerSectors.lean) | Each nonidentity power twist in a move splits into $n$ distinct simple pieces with weights $ij/n$ modulo integers. Column zero is exactly the selected image. | A simple source and the original sector data |
| `opposite_grounds` in [ChargedSectors](VOAProof/ChargedSectors.lean) | Both proposed reflecting charges have a nonzero ground state in the correct phase and total energy one | A realized Fricke move from Moonshine |
| `full_of_products` in [NoZero](VOAProof/NoZero.lean) | The full route follows from the group identification, the Leech sector identifications and compatible Moonshine products | All three inputs remain explicit |
| `primitive_lattice_eigenvalue` in [ReturnCriterion](VOAProof/ReturnCriterion.lean) | Every primitive root of the full order occurs on the complexified Leech lattice for an isometry fixing no nonzero vector | None |
| `returns_iff` in [ReturnCriterion](VOAProof/ReturnCriterion.lean) | At **any order**, a Moonshine move returns to Leech exactly when the first twist has a current. This can be read from the source alone | No assumption beyond the move and membership rules |
| `input_exists` and `full_of_room` in [RoomRoute](VOAProof/RoomRoute.lean) | Every realized Fricke move has the input for the explicit charged construction. Extending it gives the reflection needed for the full route | For the full route, compatible fields for the relevant moves, Leech frame identifications and group comparison |
| `odd_from_fixed_comparison` in [OrdinaryRecognition](VOAProof/OrdinaryRecognition.lean) | Branch separation follows from simplicity and the power law | Ordinary comparisons over the two fixed algebras |
| `full_of_reflections` in [ReturnCriterion](VOAProof/ReturnCriterion.lean) | The full route follows from the group comparison, Leech frame identifications and reflection data only where the return test fails outside the sign class | Those three inputs |
| `unit_destination` in [EnergyCases](VOAProof/EnergyCases.lean) | Every move from Moonshine passing the energy-one test lands at Leech | The test must be established for the given symmetry |
| `full_of_one` in [OneTurn](VOAProof/OneTurn.lean) | One reference per realized Moonshine symmetry outside the sign class suffices | Group comparison, Leech frame identifications and the reference constructions |
| `glue_isotropic`, `glue_selects` in [IsotropicLabels](VOAProof/IsotropicLabels.lean) | The two extra lattice directions give an isotropic subgroup and isolate the desired sectors | None |
| `place_by_reflection` in [ReflectedSector](VOAProof/ReflectedSector.lean) | Reflection matches the twisted sector with an ordinary one, including the change of fixed coordinates | The ambient VOA, currents and charged spaces |
| `ExtensionData.destination` in [FrickeExtension](VOAProof/FrickeExtension.lean) | A Fricke turn returns to the original theory up to conformal isomorphism | Strong rationality, no source currents, the Fricke ground weight and the specified summands in an auxiliary extension |
| `Cocycle.normalize` in [CocycleDescent](VOAProof/CocycleDescent.lean) | Scalar normalization on a grid modulo two independent periods, for arbitrary abelian coefficients | Normalized pentagon and hexagon laws and trivial diagonal |
| `build_from_trace` in [GlueTrace](VOAProof/GlueTrace.lean) | Construct an ordinary VOA on the two-circle subgroup, preserving every neutral field | Integral projective fields with the conformal data and the quadratic trace law |
| `Summands.destination` in [GluedReflection](VOAProof/GluedReflection.lean) | Glue and reflect to identify a Fricke destination | The stated projective fields and summands, Fricke weight and source and destination conditions |
| `full_of_fields` in [GluingRoute](VOAProof/GluingRoute.lean) | The full route using gluing, with no assumed auxiliary VOA | Group comparison, Leech identifications, and reference fields or Leech placements for Moonshine |
| `full_of_references` in [ReflectionRoute](VOAProof/ReflectionRoute.lean) | The full route, using the auxiliary construction | The group comparison, Leech identifications and Moonshine reference models |
| `class_destination` in [LatticeTurns](VOAProof/LatticeTurns.lean) | One move that removes the currents determines the destination for its entire algebraic conjugacy class on the Leech lattice | None |
| `two_way` and `sign_class_iff` in [SignReturn](VOAProof/SignReturn.lean) and [SignClass](VOAProof/SignClass.lean) | Every realized order-two move reverses. Each member of the Moonshine sign class admits a move to Leech | None |
| `leech_iff_sign` and `nonfricke_iff_sign` in [RecognizeSign](VOAProof/RecognizeSign.lean) | Among realized Moonshine involutions, returning to Leech, being non-Fricke and belonging to the sign class are equivalent | None |
| `grid_opposites` and `realized_poles` in [GridOpposites](VOAProof/GridOpposites.lean) and [GridPoles](VOAProof/GridPoles.lean) | One opposite-row product respects phases, recovers all prescribed returns and yields the two Fricke poles | None beyond the stated move and Fricke hypotheses for the poles |
| `fricke_poles` in [FrickePoles](VOAProof/FrickePoles.lean) | The inverse-row product gives a normalized vacuum double pole and the first oscillator as simple pole | Compatibility with the full charged construction remains open |
| `sign_cubic`, `sign_destination` in [SignExclusion](VOAProof/SignExclusion.lean) and [SignRoute](VOAProof/SignRoute.lean) | Every admissible move using the defining Moonshine sign involution or a conjugate returns to Leech | None |
| `table_iff`, `finite_window` in [TableCriterion](VOAProof/TableCriterion.lean) and [TableRoute](VOAProof/TableRoute.lean) | One finite range of products suffices to identify any candidate. The cutoff depends only on Moonshine | None |
| `one_destination` in [TwistOrbit](VOAProof/TwistOrbit.lean) | Once a Leech symmetry gives a current-free target, all its targets are isomorphic | None |
| `choose_twist`, `orbit_reduction` in [ChooseTwist](VOAProof/ChooseTwist.lean) and [OrbitRoute](VOAProof/OrbitRoute.lean) | For each such symmetry one can choose any irreducible lowest-weight twist for the comparison with Moonshine | None |
| `endpoint_unique` | Every finite endpoint at three copies is Moonshine | Two local Moonshine identifications |
| `optimal_pair`, `sharp_route` in [OptimalRoute](VOAProof/OptimalRoute.lean) | Every two-step solution passes through Leech. The pair (30, 2) is least among **all** successful two-step order pairs | None |
| `inversion_unique` in [InversionUnique](VOAProof/InversionUnique.lean) | Every eligible irreducible inversion twist is isomorphic to the explicit one, including all fractional fields | None |
| `optimal_destination`, `sharp_destination` | Every successful pair ending in order two gives Moonshine. In particular the finite destination at (30, 2) is unique | None |
| `full_of_neighbors` | The full goal with an independently specified group | Higher-order current-free neighbors of Leech, current-free neighbors of Moonshine, and a group isomorphism |

“None” means no additional classification or construction hypotheses. Statements about successful paths still require a path. [Path.record](VOAProof/CanonicalRoute.lean) records intermediate vertices, so the passage theorem can distinguish two walks with the same orders.

## Which theories and moves count?

[Classes](VOAProof/Classes.lean) takes **all** nonzero strongly rational holomorphic complex VOAs in LeanVOA's universe-zero conventions, up to bijective conformal VOA isomorphism. A theorist cannot omit a competing theory, duplicate a vertex under another name, or choose an arbitrary list of permitted moves. Even a path of length zero needs a qualifying representative.

[Orbifolds](VOAProof/Orbifolds.lean) specifies a positive, type-zero cyclic extension. Both endpoints must qualify. The symmetry and its dual have the stated exact order and share the full fixed algebra. Each nonidentity power requires a genuine irreducible twisted module with positive lowest weight. The corresponding target eigenspace is identified, compatibly with every fixed mode, with the selected summand. For generators this is the integral-weight space. For other powers the definition requires the full fixed space of a normalized lift. Products are those of the target VOA, graded by its dual symmetry.

This is our formal interpretation of the cyclic operation in [van Ekeren, Möller and Scheithauer](https://arxiv.org/abs/1507.08142). Equivalence with the usual fusion-theoretic construction, including compatibility of lift choices, has yet to be formalized. The lower bounds use only necessary fixed-algebra and membership properties.

## Two arguments behind the bounds

1. A weight-one state gives a derivation. [CurrentSpectrum](VOAProof/CurrentSpectrum.lean) uses generalized eigenspaces and exponentials to show that finite symmetry forces every such zero mode to vanish. If a current remained, [FiniteQuiet](VOAProof/FiniteQuiet.lean) would produce operators with commutator equal to the identity on a nonzero finite-dimensional quotient. Taking the trace gives a contradiction. This works at every central charge.
2. At central charge 8 or 16 the character cannot have a missing weight-one term. [LowCharge](VOAProof/LowCharge.lean) applies Zhu modularity to the single adjoint module. [CharacterBound](VOAProof/CharacterBound.lean) and [ThermalBound](VOAProof/ThermalBound.lean) compare the character at two temperatures and their reciprocals. If weight one vanished, the vacuum and higher terms would give a strictly positive sum where modular symmetry requires zero. At charge 24 a separate [Lie algebra argument](VOAProof/Membership.lean) rules out a direct step.

## Why the Leech and Moonshine numbers appear

At central charge 24, write *d* for the dimension at weight one. [Character24](VOAProof/Character24.lean) proves the character is *j* − 744 + *d*, both analytically and coefficient by coefficient. Thus even without knowing *d*, we know the dimension at weight two. [Rigidity24](VOAProof/Rigidity24.lean) shows that a conformal inclusion of the concrete Leech or Moonshine theory into a qualifying theory is automatically onto. For Moonshine, constructing the inclusion remains a separate question.

The next step follows the ideas of Dong and Mason on [small central charges](https://arxiv.org/abs/math/0203005) and [effective central charge](https://arxiv.org/abs/math/0201318).

1. [PrimaryTrace](VOAProof/PrimaryTrace.lean) proves trace vanishing for primary states of weight two. [QuadraticCurrent](VOAProof/QuadraticCurrent.lean) and [Killing24](VOAProof/Killing24.lean) deduce that the Killing form on currents equals the invariant pairing times (*d* − 24)/12.
2. At *d* = 24 the Killing form vanishes. A [second trace](VOAProof/SecondTrace.lean) on weight two instead gives **32,760** times the pairing. A [solvable Lie algebra argument](VOAProof/SolvableTrace.lean) then forces every commutator to vanish. [CurrentTrichotomy](VOAProof/CurrentTrichotomy.lean) proves the three alternatives of zero, nonzero semisimple, or 24-dimensional abelian currents.
3. Nonzero semisimple currents cannot all disappear in a single cyclic move. Consequently the last theory with currents has 24 commuting ones. [Heisenberg24](VOAProof/Heisenberg24.lean) builds dual bases and proves the oscillator relations. [GroundStates](VOAProof/GroundStates.lean) splits off 24 single and 300 symmetric double oscillators at weight two. [Charges24](VOAProof/Charges24.lean) proves the spanning result for actual simultaneous eigenvectors without assuming diagonalizability.
4. [Sugawara24](VOAProof/Sugawara24.lean) recovers the conformal vector as half the quadratic sum over dual currents. Pairing with an arbitrary weight-two test state turns this identity into a trace calculation. [ChargeNorm](VOAProof/ChargeNorm.lean) then gives every highest-weight charge at grade *n* squared length 2*n*.
5. [ChargeProducts](VOAProof/ChargeProducts.lean) uses the leading nonzero product to add charges. [OppositeCharges](VOAProof/OppositeCharges.lean) finds negatives via the invariant form. Polarization gives integral pairings. A nonzero charge cannot first occur in grade zero or one. The theorem `highest_line` proves multiplicity one for homogeneous highest states at **every** charge. For two such states the inner product determines the first nonzero mode. Swapping them changes that coefficient by the parity sign of their pairing.
6. [Shell24](VOAProof/Shell24.lean) pairs a weight-two ground state with a state of opposite charge. The leading product is a nonzero multiple of the vacuum. These pairings distinguish the charges. Their common kernel is invariant, so if it were nonzero, Lie's theorem would give a simultaneous eigenvector in it. Pairing that vector with its opposite gives a contradiction. This proves the basis statement. Distinct nonopposite shortest vectors have inner products in {−2, −1, 0, 1, 2}.
7. [ChargeLattice](VOAProof/ChargeLattice.lean) chooses a complex basis of 24 shortest charges. Pairing against it embeds the entire charge group in 24 integer coordinates. The basis gives the opposite rank bound. The result is a LeanVOA `IntegralLattice` built from the theory.

## Recovering the coordinates

There is a second numerical coincidence. Group the 196,560 shortest vectors into opposite pairs. That gives **98,280 lines**, exactly the number of monomials of degree five in 24 variables. We can use this equality to recover perpendicular axes without choosing a symmetry group.

For a shortest vector *x*, put *t* = ⟨*x*, *y*⟩ and *q* = ⟨*y*, *y*⟩. The polynomial

$$t(4t^2-q)(t^2-q)$$

vanishes on every other shortest line. On *x* itself it equals 2,880. Choosing one representative of each pair gives 98,280 independent quintics, enough to interpolate **every** homogeneous quintic. [Quintic](VOAProof/Quintic.lean) proves this over the rationals.

- [Divergence](VOAProof/Divergence.lean) differentiates the interpolation formula and uses Euler’s identity. [ShellMoments](VOAProof/ShellMoments.lean) obtains all five even moments through degree ten.
- [ShortGeneration](VOAProof/ShortGeneration.lean) proves that the shortest vectors generate the entire lattice.
- [KissingFace](VOAProof/KissingFace.lean) proves that each vector *w* of squared length eight admits exactly 46 ordered decompositions into two shortest vectors. The differences of the two summands give 23 perpendicular directions. Together with *w* these give the [24 axes](VOAProof/KissingAxes.lean). In [these coordinates](VOAProof/AxisCoordinates.lean) the ordinary dot product is eight times the lattice pairing.
- [ShellPerfect](VOAProof/ShellPerfect.lean) proves unimodularity. A shortest representative of a nontrivial dual coset would contradict the first three moments modulo five.

## Why five dots determine 24 coordinates

The perpendicular axes still have no preferred order or signs. [IntegralCoordinates](VOAProof/IntegralCoordinates.lean) fixes signs using a vector with odd coordinates. [BinaryShadow](VOAProof/BinaryShadow.lean) recovers the even part by halving coordinates and reading their parity. The possible strings form a self-dual binary code. Every weight is divisible by four. A word of weight four would give a forbidden short vector, so the [minimum distance](VOAProof/CodeBridge.lean) is at least eight.

How much choice is left in this code?

1. **Split the positions in half.** The [weight calculation](VOAProof/WeightTable.lean) gives 2,576 words with twelve ones. Pick any one. Set aside one position on each side. Knowing the eleven remaining bits on the first side and the set-aside bit on the second determines a [whole word](VOAProof/Dodecad.lean). All choices of these twelve bits occur.
2. **Make an eleven by eleven table.** Turn on one of the eleven bits at a time. Mark the zeros on the opposite eleven positions. Each row has five marks. Two different rows overlap in two marks. The same holds for columns. This is a [biplane](VOAProof/Biplane.lean).
3. **Draw the pentagons.** Pick one row. Its five marks are the dots. Each other row meets it in a pair, giving one edge between dots. No pair can repeat, since its two columns already meet in the chosen row and the row giving the edge. The ten rows therefore label all ten edges. Each outside column selects five edges, with two at every dot. That draws a pentagon.
4. **Count what remains.** Label the dots around the first pentagon. Each other pentagon shares exactly two edges with it. Lean checks the [small enumeration](VOAProof/Pentagons.lean) in its kernel. There are precisely five possibilities, and the five remaining columns must all be different. This forces the [entire table](VOAProof/Design.lean) up to relabeling.
5. **Put the positions back.** The [common labels](VOAProof/Labels.lean) match all 24 positions. The eleven rows and the complementary twelve-one word generate the code. [GolayUnique](VOAProof/GolayUnique.lean) proves equivalence in both directions, hence identifies the code with the concrete extended binary Golay code.

The [coordinate criterion](VOAProof/CodeBridge.lean) now places the Leech vectors in our lattice. [ShellIsometry](VOAProof/ShellIsometry.lean) extends the matching to an isometry of lattices. This proves [the geometric theorem](VOAProof/LeechUnique.lean) within the same Lean build as the route. No external uniqueness theorem is a premise.

**Even without a lattice**, any two sets of 196,560 unit vectors in 24 dimensions separated by at least 60 degrees agree up to one orthogonal transformation. The [separate spherical proof](Spherical/) assembles Math, Inc.’s Lean formalization of the Bannai–Sloane argument. The integral proof above identifies the concrete lattice used by LeanVOA and works independently.

## Why the lattice determines the products

The geometric theorem gives a common set of names for charges in any two qualifying theories in the abelian case. Each charge has a one-dimensional space of highest states. Choosing a vector on each line introduces an arbitrary scale. We need to show that the choices can be made consistently across infinitely many products.

**First fix the scales.** In the Jacobi identity for three highest states, use the last nonzero mode for each adjacent pair and go one mode higher for the outer pair. Both infinite sums collapse to a single term. This gives [associativity of the leading products](VOAProof/LeadingAlgebra.lean). Their exchange signs are already known. Dividing the leading coefficients by LeanVOA’s lattice coefficients gives a symmetric cocycle.

There is a simple reason this last ambiguity disappears. The cocycle defines an abelian extension of the charge lattice by nonzero complex scalars. Lift any integral basis. Since there are no relations among the basis vectors and the lifts commute, this gives a [section of the extension](VOAProof/CocycleSplit.lean). Its scalar coordinates [normalize every highest line](VOAProof/NormalizeLines.lean) at once.

**Then match all the states.** The [oscillator spanning argument](VOAProof/OscillatorSpan.lean) rules out a missing subspace by descending to the first grade where an orthogonal vector could occur. A common eigenvector there would be a highest state. Its product with an opposite state contradicts orthogonality. We can now [pair descendants](VOAProof/ParallelStates.lean) by applying corresponding current operators in the same order. Moving these operators across the [invariant pairing](VOAProof/PairingMatch.lean) proves that every linear relation on one side holds on the other.

**Finally match every mode.** The [translation identity](VOAProof/ChargeRecursion.lean) gives a recursion in the direction of each individual charge. This allows the rank-one argument in LeanVOA to work in 24 dimensions. The leading coefficient determines all the others on highest states. Commuting past currents and applying Jacobi extends the equality to all states. The two quadratic expressions for the conformal vector also match. [Reconstruction](VOAProof/Reconstruction.lean) concludes with a bijective conformal homomorphism.

## Why the concrete lattice theories qualify

There is a subtle existence question even after uniqueness. A vertex of this graph has conditions on **every representation** of the theory. Checking the multiplication within the theory itself leaves that question open.

Think of the lattice as a collection of allowed charges. Measuring an unknown charge in each lattice direction gives a number. The [integral spectrum proof](VOAProof/IntegralSpectrum.lean) shows that these readings are integers. It adapts Popov’s rank-one oscillator argument in LeanVOA. The current of the charge itself gives a translation formula with coefficient one, while its squared length enters the commutator.

Why does this matter? A list of integer readings defines a point of the **dual** lattice. For a unimodular lattice the dual is the lattice itself. So the theory already contains the opposite charge. We can cancel the charge of a state, use the resulting neutral state to produce a copy of the original theory, and restore the charge. [HighestCharge](VOAProof/HighestCharge.lean) checks that neither step loses the original vector.

Two spanning arguments make this work for every admissible representation.

1. [JointSpectrum](VOAProof/JointSpectrum.lean) separates the simultaneous charges. A single vector involves finitely many readings in each basis direction, even in an infinite-dimensional representation.
2. [ModuleOscillators](VOAProof/ModuleOscillators.lean) removes the oscillations one direction and frequency at a time. Using the integral dual basis keeps all the other directions undisturbed.

[VacuumCopies](VOAProof/VacuumCopies.lean) deduces complete reducibility and uniqueness of the irreducible ordinary representation. [ConcreteLattice](VOAProof/ConcreteLattice.lean) verifies the identities on LeanVOA’s fields. [RouteMembers](VOAProof/RouteMembers.lean) supplies the two integral pairings from the explicit E₈ dual weights and the isometry from the order-30 neighbour to Leech.

## Why the fractional move works

How can we check an identity at a fractional displacement when the familiar lattice proof only works at whole displacements? The trick is to move the indices along with the states. In these coordinates both sides are polynomials.

Write $\rho$ for the three Weyl vectors together. Introduce a parameter $j$ and shift the momentum by $j\rho/30$. First take $j=30s$ for a nonnegative integer $s$. Then $s\rho$ is a lattice vector. [Right multiplication](VOAProof/MomentumTranslation.lean) by its exponential gives an invertible change of coordinates. The [oscillator calculation](VOAProof/IntegralShift.lean) shows that only the zero mode of a current changes. Its extra scalar is exactly the correction in [Li’s shift formula](VOAProof/ShiftCreation.lean). Induction on oscillator words now [identifies the shifted fields](VOAProof/ShiftInterpolationNodes.lean) with the ordinary fields in those coordinates. Jacobi follows at every such displacement.

There is a catch. At a fixed mode number, a coefficient can disappear just because the shift changed the allowed residue class. For a state of charge $a$, follow the index

$$30n-j\langle\rho,a\rangle$$

measured in thirtieths. With $n$ fixed, the mode is now a finite sum of polynomial corrections. The [uniform truncation proof](VOAProof/ShiftBounds.lean) gives one finite window for each Jacobi sum that works for every $j$. Each side is therefore a vector-valued polynomial, even though the space of states is infinite-dimensional.

Apply any linear functional. The two ordinary polynomials agree at $0,30,60,\ldots$, so they agree everywhere. Linear functionals separate vectors. This gives [the identity in moving coordinates](VOAProof/ShiftIdentity.lean). Undo the index change, split each eigenstate by charge, and we obtain [twisted Jacobi](VOAProof/ShiftJacobi.lean) in LeanVOA’s conventions.

### Which states make the Leech theory?

[ShiftWeights](VOAProof/ShiftWeights.lean) proves positivity in all 29 shifted cosets, occurrence of every dual eigenvalue and the integral selection rule for generators. It gives an explicit counterexample to taking every integral state for composite order. [ShiftLift](VOAProof/ShiftLift.lean) constructs the lift on the full lattice state space. In sector *i*, put *j* = 30 − *i*. On momentum *x* the exponent of its phase is ⟨ρ, *x*⟩ + 31*j* modulo 30. Its fixed space is exactly the gluing condition. [ShiftSelection](VOAProof/ShiftSelection.lean) derives equivariance from twisted Jacobi and the shifted current zero mode. [SectorGluing](VOAProof/SectorGluing.lean) reduces the entire step to twisted Jacobi for the explicit fields.

The idea behind the fields is to move each momentum *x* to *x* + *jρ*/30. Squaring the new momentum predicts the energy change

$$\frac{j}{30}\langle\rho,x\rangle + \frac{31j^2}{30},$$

since the squared length of the three Weyl vectors together is 1,860. [ShiftDelta](VOAProof/ShiftDelta.lean) defines the coefficients of Li’s shift operator recursively. Each correction lowers oscillator degree, so the [field formula](VOAProof/ShiftFormula.lean) is a finite sum on every homogeneous state. This also proves irreducibility. A subspace stable under the new modes is stable under the original modes by induction on oscillator degree. [ShiftEnergy](VOAProof/ShiftEnergy.lean) recovers exactly the predicted energy from the first two corrections to the conformal vector. [ShiftSupport](VOAProof/ShiftSupport.lean) checks the vacuum, truncation and the sign of the fractional indices.

Why should the two sides fit together? Each selected sector is a translate of the same common lattice, with all its oscillators. [SectorCharts](VOAProof/SectorCharts.lean) gives coordinates on both sides. [SectorMap](VOAProof/SectorMap.lean) projects onto the requested Leech eigenvalue and carries the coordinates across. Lean proves the image and injectivity on that eigenspace directly.

The delicate point is multiplication. A lattice state carries a sign, and a change of momentum changes the mode number. Right multiplication in the twisted group algebra takes care of the sign by the cocycle identity. The difference of the two lattice pairings gives exactly the mode shift. This proves agreement on [every pure exponential](VOAProof/SectorExponentials.lean). The product of opposite exponentials recovers a current one coefficient after the vacuum. Those currents generate all oscillator descendants. Thus the [iterate formula](VOAProof/SectorClosure.lean) from twisted Jacobi propagates the agreement to every state.

## Why a finite quotient survives inversion

The Leech theory has infinitely many states. There is a useful way to ask how many survive once we discard products of the form *a*₍₋₂₎*b* and their linear combinations. The space we discard is called C₂. For Leech, the quotient is finite dimensional. Passing to the states fixed by inversion poses a problem. A product of two odd states can be fixed even though neither factor is available in the smaller algebra.

The proof specializes [Miyamoto’s cyclic orbifold argument](https://arxiv.org/abs/1306.5031). Two Leech currents can be scaled so their mode-one product is the vacuum and their higher products vanish. This one pair suffices.

1. Allow a fixed left factor and either parity on the right, at every mode at most −2. In the resulting quotient, [Jacobi and skew symmetry](VOAProof/OddFunctional.lean) give a parity constraint. After multiplying by a shifted factorial, the same sequence must be polynomial and alternating polynomial. Its even and odd subsequences force it to vanish. [Projecting by weight](VOAProof/OddTorsion.lean) then shows that repeated translation eventually kills each odd state. Ambient C₂-cofiniteness gives a [uniform cutoff](VOAProof/OddBound.lean) above which all odd states disappear.
2. For two odd inputs, write down their products in a row, indexed by output weight *n*. Jacobi reduces either input while keeping the whole row. [Only finitely many rows are needed](VOAProof/FiniteRows.lean) to span all of them.
3. Here is the short linear algebra step. Translation of the first input implies that multiplying column *n* by *n* preserves the row space. If a column survives, evaluation there, followed by a suitable scalar functional, is a [dual eigenvector](VOAProof/RowSupport.lean) with eigenvalue *n*. Only finitely many columns can survive.
4. [Average the right factor](VOAProof/FixedCofinite.lean) to return to products inside the fixed algebra. This proves C₂-cofiniteness there. For Moonshine, project single products onto the [twisted summand](VOAProof/MoonSummand.lean). Simplicity forces this summand to be irreducible over the fixed algebra, so LeanVOA’s proof of Buhl’s spanning theorem applies. The two finite quotients together surject onto the Moonshine quotient.

## Why Moonshine is rational and holomorphic

[MoonZhu](VOAProof/MoonZhu.lean) reduces both properties to a concrete calculation. Moonshine’s **Zhu algebra has dimension one**. This is a different quotient from C₂. Finiteness alone gives no such dimension calculation.

Here is why one dimension suffices. The vacuum survives in Zhu’s algebra, and every positive-weight class would have to vanish, as one sees by acting on the vacuum. On the bottom of any weak module, all positive-weight zero modes would then act by zero. [Translation](VOAProof/BottomModes.lean) preserves this bottom but raises energy by one. Since the energy operator is zero there, translation must kill every bottom vector. Each nonzero such vector generates a copy of the original theory.

The delicate point is splitting extensions. Quotient an admissible module by the sum of all its vacuum copies. [Lift a bottom vector](VOAProof/LiftBottom.lean) and subtract the positive-energy part of the error using the inverse energy operator on that part. Every lowering mode of the corrected lift would have negative energy inside a sum of vacuum copies. It must vanish. The lift is itself a bottom vector and so was already in that sum. [Induction on the admissible level](VOAProof/ZhuCopies.lean) finishes the argument, even for infinite-dimensional levels.

The [finite test](VOAProof/FiniteZhu.lean) only requires vanishing in positive weights below a C₂ cutoff. Higher weights follow by taking the leading term of each Zhu circle product. This proves existence of a finite range, without computing its endpoint or establishing the vanishing for Moonshine.

### Three integers and Conway’s triality

For Moonshine we can say exactly which grade to check. [WeightTwoTest](VOAProof/WeightTwoTest.lean) proves

$$\dim A(V^\natural)=1 \quad\Longleftrightarrow\quad (V^\natural)_2\subseteq O(V^\natural).$$

Here $A(V)=V/O(V)$ is Zhu’s algebra. The right side asks whether every one of the 196,884 independent weight-two states becomes zero in this quotient. Each of the following steps is checked.

* LeanVOA proves that weight two generates the Zhu algebra of a particular frame subalgebra, usually written $V_0^+$. If all weight-two classes die in Moonshine, every conformal copy of that subalgebra has [only scalar image](VOAProof/ZhuFrames.lean) in Moonshine’s Zhu algebra.
* To cover the Leech part, use Conway’s order-three coordinate change $\xi$. In the first column of the Miracle Octad Generator, write the four entries as $a,b,c,d$. The top entries for $x,\xi x,\xi^2 x$ are $a$, $(-a+b+c+d)/2$ and $(-a-b-c-d)/2$. They are integers and add to zero. At least one is even. That is exactly the membership test for the frame sublattice. Applying the observation to each charge shows that [three copies suffice](VOAProof/FrameCover.lean).
* [Triality](VOAProof/TrialityCover.lean) moves one half of the twisted summand into the Leech part. An extraspecial group element exchanges the halves. Thus conformal copies of the Leech part span Moonshine. Only the vacuum class survives under the weight-two hypothesis.

The converse follows by evaluating zero modes on the vacuum. The next step replaces this entire weight-two test by a single trace.

### One number detects all 196,884 classes

Let $H$ be left multiplication by the conformal class on Moonshine’s finite-dimensional Zhu algebra. The number in question is $\operatorname{Re}\operatorname{tr}(H)$. This trace is taken on the quotient itself. The familiar graded character of Moonshine counts a different space.

[TraceCriterion](VOAProof/TraceCriterion.lean) proves that zero trace is equivalent to the weight-two test given a rank-one representation calculation. **That calculation is now proved.** [LineTrace](VOAProof/LineTrace.lean) uses LeanVOA’s rank-one character table. Each coordinate idempotent acts through a projection, whose trace is the dimension of its image. The energy values are nonnegative rational numbers, and only the vacuum has energy zero. Only three squared lengths occur, 4, 8 and 16. [LeechLines](VOAProof/LeechLines.lean) tracks the inclusion along each lattice line, including its sign correction. [TraceFrame](VOAProof/TraceFrame.lean) uses Conway’s 24 perpendicular axes. Nonnegative contributions with zero sum must each vanish. Applying the same argument to sums and differences of axes recovers the cross terms.

There is a candidate for proving the trace vanishes, suggested by [Tuite and Van’s work on exceptional vertex algebras](https://arxiv.org/abs/1401.5229). [SixthRelation](VOAProof/SixthRelation.lean) writes down a specific combination of Virasoro descendants through weight six. If it is a sum of the indicated products of weight-two states, then each energy eigenvalue $h$ obeys

$$h(124h^2-434h+374)=0.$$

The quadratic has discriminant $4\cdot713$, so the only rational possibility is zero. [RationalEnergy](VOAProof/RationalEnergy.lean) checks this argument on each eigenspace, even if the whole algebra is not semisimple. [FrameEnergy](VOAProof/FrameEnergy.lean) reduces rationality to the norm-eight line theory. [TraceRoute](VOAProof/TraceRoute.lean) discharges the rationality hypothesis and proves the equivalence with dimension one. We prove the weight-six identity below.

### Averaging a single pair

There is a way to obtain the identity without writing down an entire basis. [MoonPrimary](VOAProof/MoonPrimary.lean) takes a shortest lattice vector and its negative. Their symmetric combination gives a weight-two primary, a state killed by the positive Virasoro modes. We rescale a second copy so that the leading product of the pair is the vacuum.

Average the products of this pair over the finite automorphism group. [PrimaryDescent](VOAProof/PrimaryDescent.lean) and [VirasoroSix](VOAProof/VirasoroSix.lean) show that the averages and the proposed vacuum descendants obey the same two lowering equations. At the first weight where they differ, the difference would be a nonzero invariant primary. Thus the absence of such primaries at weights two through six would prove the identity. [OrbitSix](VOAProof/OrbitSix.lean) checks this implication.

[NeutralSix](VOAProof/NeutralSix.lean) proves a restriction on any such invariant. One sign symmetry removes the twisted states. Other signs force the lattice charge to be twice a lattice vector. A nonzero doubled charge costs at least eight units of weight. Through weight seven, only oscillations of charge zero survive. Excluding the remaining invariant primaries is still open in this development.

### Comparing two averages

There is a more direct way to reach the weight-six identity. Imagine adding up the contributions of the shortest Leech vectors, then doing the same with pairs of ordinary oscillations. These look like quite different ways of sampling Moonshine. After averaging over symmetries, they agree up to an explicit correction for the conformal vector.

Here is the precise comparison. Write $u[k]v$ here for the ordinary mode $u_kv$, put $k=3-n$, and write $q_{ab}=h_a(-1)h_b(-1)\mathbf1$ in an orthonormal frame. Let $B_n$ be the mean of $x[k]x/(x,x)$ over the 98,280 shortest lines, with $x=e^\alpha+e^{-\alpha}$. Form

$$
K_n=\frac12\sum_{a,b} q_{ab}[k]q_{ab}
-\frac{1}{12}\omega[k]\omega-299B_n.
$$

**Lean proves that the group average of $K_n$ is zero for every $n$.** The proof uses LeanVOA’s rational commutant theorem. [InvariantPairs](VOAProof/InvariantPairs.lean) extends it to complex, vector-valued pairings. [OrbitPairs](VOAProof/OrbitPairs.lean) applies this to averaged modes. Only the ordinary pairing and the product of the two pairings with $\omega$ can contribute. The 300 quadratic states include one conformal direction of squared length 12. Removing it leaves 299, which explains both constants. [ShellAverage](VOAProof/ShellAverage.lean) checks the cancellation.

Let $D_n$ denote the explicit vacuum descendant in [VirasoroSix](VOAProof/VirasoroSix.lean) divided by 196,883. [ShellRelation](VOAProof/ShellRelation.lean) proves that the following three equalities settle the trace question.

$$
B_4-D_4=K_4/21229,\qquad B_5-D_5=K_5/21229,
$$

$$
B_6-D_6=-\frac{11}{36049}K_6
+\frac{2304}{58868017}L_{-2}K_4
+\frac{192}{4528309}L_{-1}^2K_4.
$$

The reason is that averaging commutes with every Virasoro operator. The right sides disappear, leaving a combination of vacuum descendants in the span of the required Zhu relations. This argument bypasses the question about invariant primaries. It remains to verify the three equalities inside the Leech theory.

**The shortest-vector side is now computed in Lean.** [ShortExpansion](VOAProof/ShortExpansion.lean) shows that two equal charges cannot contribute below weight eight. The opposite charges contribute the even part of a Schur polynomial. [PolynomialMoments](VOAProof/PolynomialMoments.lean) extends the shell moments from lattice vectors to polynomial coordinates by interpolation on the Conway grid. [MixedMoments](VOAProof/MixedMoments.lean) separates the mixed terms by polarization. [ShellPolynomial](VOAProof/ShellPolynomial.lean) then evaluates all three averages $B_4,B_5,B_6$ in the actual lattice theory. For example, with $S_{rs}=\sum_a h_a(-r)h_a(-s)$ acting on the vacuum,

$$B_4=S_{13}/18+S_{22}/48+S_{11}^2/312.$$

[NormalPair](VOAProof/NormalPair.lean) bounds the normal-ordering sum by seven possible terms. [QuadraticPolynomial](VOAProof/QuadraticPolynomial.lean) sums the ordinary oscillator pairs. [RaisePolynomial](VOAProof/RaisePolynomial.lean) computes the Virasoro action by commuting each operator past a pair of oscillators. These formulas put both sides in the same polynomial ring.

[CompareShell](VOAProof/CompareShell.lean) proves all three displayed equalities there. The coefficients are exact. No numerical approximation or assumption about invariant primaries enters the proof. [MoonAttainment](VOAProof/MoonAttainment.lean) follows the implications back to the second edge of the graph. This completes the proof of the shortest walk.


## What happened to the original seven assumptions?

The [old interface](VOAProof/Frontier.lean) allowed arbitrary labels and arbitrary permissions. [Boundary](VOAProof/Boundary.lean) gives counterexamples to that version. Here is how each issue is handled in the fixed graph.

| Old field | Current result |
|---|---|
| `low` | The needed obstruction is proved directly at charges 8 and 16. This bypasses full low-charge lattice classification. |
| `split` | Proved. The abelian case is the concrete Leech theory. |
| `fromLeech` | The order-two case is proved. Every current-free successor has the full Moonshine character. Identifying its products for larger orders remains. |
| `fromMoon` | The trichotomy and reverse fixed-algebra obstruction reduce this to the current-free Moonshine identification. |
| `shiftAdmissible` | Proved. All 29 nonidentity powers, the Leech gluing maps and both endpoint memberships are checked. |
| `inversionAdmissible` | Proved. The cyclic construction and both endpoint memberships are checked. |
| `normalForm` | The unrestricted order bound is proved directly. The proof follows one returning component and needs no prescribed coordinates on the others. |

## Putting a periodic symmetry in Lie coordinates

A possible first move to Leech fixes a commuting family of currents. Take all currents commuting with that family. [StableCartan](VOAProof/StableCartan.lean) proves that they form a Cartan subalgebra preserved by the original symmetry. The key observation is that opposite cyclic degrees pair under the Killing form. [FixedTorus](VOAProof/FixedTorus.lean) uses this to eliminate the nilpotent part of each homogeneous element. Repeated bracketing then gives a short induction on the cyclic degree.

How can we move this Cartan to familiar coordinates? [CartanConjugacy](VOAProof/CartanConjugacy.lean) proves conjugacy for finite-dimensional complex Lie algebras with nondegenerate Killing form. Join two regular points by a complex line. Only finitely many points of that line can fail to be regular, since a single polynomial detects failure. Removing finitely many points leaves the line connected. [LieFlow](VOAProof/LieFlow.lean) and [CartanOrbit](VOAProof/CartanOrbit.lean) use the inverse function theorem to show that the conjugacy class is locally constant along the remaining line. Hence it is constant. The proof also shows that every Cartan occurs this way.

[CurrentCartan](VOAProof/CurrentCartan.lean) applies the theorem to three copies of E₈. [LatticeCartan](VOAProof/LatticeCartan.lean) checks that the standard lattice currents give a Cartan. This puts the symmetry in coordinates where it preserves the standard Cartan. It can still permute root spaces.

## Why the first number is 30

A symmetry can exchange whole copies of E₈. Even inside one copy it can move the roots. Why couldn’t either freedom buy a shorter period?

[RegularCartan](VOAProof/RegularCartan.lean) finds a direction that the root permutation fixes and that is perpendicular to no root. To see why such a direction exists, average each coroot around its orbit. If a root missed every one of those averages, its root vector would commute with every fixed current. By our choice of Cartan the vector would then belong to the Cartan, which is impossible. An integral combination of the averages avoids all the finitely many forbidden hyperplanes at once.

[RootBlocks](VOAProof/RootBlocks.lean) recovers the three copies from which roots have nonzero inner product. Follow one copy until it returns. Its returning symmetry preserves the direction just found. Use reflections to put that direction in the positive chamber. The images of the simple roots now have nonnegative integer coordinates.

Here the Weyl vector $\rho$ does two jobs. Pairing with it adds the coordinates, so each image has pairing at least one. Since $\rho$ is itself a positive combination of simple roots, $\langle\rho,f\rho\rangle\geq\langle\rho,\rho\rangle$. The two vectors have the same length, so they coincide. The roots of height one must therefore permute among themselves. But the coefficients of $\rho$ in this basis are

$$46,\quad68,\quad91,\quad135,\quad110,\quad84,\quad57,\quad29.$$

They are all distinct. Each simple root must stay put. [Chamber](VOAProof/Chamber.lean) and [RootReturn](VOAProof/RootReturn.lean) prove this argument.

Only scalar multipliers remain on the returning root lines. They multiply as a lattice character because adjacent root vectors have a nonzero bracket. A multiplier equal to one would let us sum opposite root vectors around the cycle to get two fixed currents with nonzero bracket. [UnrestrictedOrder](VOAProof/UnrestrictedOrder.lean) isolates that bracket in the original copy. The fixed currents commute, so every root must have nontrivial multiplier.

Finally [Alcove](VOAProof/Alcove.lean) puts the character in the fundamental alcove. The eight simple labels and the distance from the highest-root wall are positive integers. They contribute to the period with coefficients $2,3,4,6,5,4,3,2$ and $1$. Even setting every label to one costs **30**. The constructed shift attains equality.

The Jordan decomposition argument builds on Oliver Nash’s work in Mathlib’s *Weights.Killing*. The regular-element argument uses Mathlib’s formalization of Barnes’s lemma in *CartanExists*.

## When the second turn is a half-turn

Every successful two-move walk whose second symmetry has order two reaches the same extension problem. The source is Leech. Its symmetry is inversion up to conjugacy. Split the destination into an even sector, which the dual involution fixes, and an odd sector, which changes sign. The even sector is already known. Suppose we can match the odd states with those in Moonshine in a way that respects the action of every even state. Could the products of two odd states still differ?

[DoubleRigidity](VOAProof/DoubleRigidity.lean) proves that one change of scale on the odd states identifies **every** product. Here is why. Normalize both invariant bilinear forms at the vacuum. On the even sector they agree. On the odd sector compare them first in just one occupied weight. This space is finite dimensional. Comparing the two forms gives a linear operator, so over the complex numbers there is an eigenvector. The forms are proportional on that vector. Invariance propagates the same ratio to all states obtained by acting with even elements. [OddPair](VOAProof/OddPair.lean) proves that these span the entire odd sector.

Pair an odd-odd product with an even test state. Invariance moves one odd factor across the pairing, and skew symmetry lets the even state act first. Thus the single ratio determines the discrepancy in every odd-odd product. Taking a square root removes it.

[InversionRecognition](VOAProof/InversionRecognition.lean) applies this theorem to arbitrary representatives of an edge. This leaves a question purely about the source. Is there any freedom in the irreducible twisted module from which we take the new states?

## Why there is only one inversion twist

The lowest energy space in the explicit construction has dimension 4,096. Imagine a second candidate whose lowest energy and dimension are both unknown. Run the same calculation on the two spaces together. We will show that **every linear relation** among the operators observed at the bottom of the known module also holds at the bottom of the candidate.

1. **Start half a step too high.** In the [twisted Jacobi identity](VOAProof/TwistRelation.lean), choose the first index half a step above the one that preserves energy. On a lowest energy state both ordered products vanish. The other side of the identity now gives a useful recurrence.
2. **Remove oscillators.** Taking a current as the first field lets us strip off one creation operator. [GroundWords](VOAProof/GroundWords.lean) proves by induction that the bottom action of every state of charge $a$ lies on the line of the bare exponential $e^a$. The proportionality holds simultaneously in both modules.
3. **Fold the lattice modulo two.** Use $e^a-e^{-a}$ against $e^b$ in the same identity. The two output charges are $b+a$ and $b-a$. At the leading index for the shorter charge, all its higher terms vanish. The other terms lie on the line for the longer charge. Hence the two lines coincide. [GroundCosets](VOAProof/GroundCosets.lean) makes this comparison precise.
4. **Read the answer in the known module.** There are $2^{24}$ residue classes. The known ground operators give a basis of the full matrix algebra, which has dimension $4096^2=2^{24}$. The explicit normalization on each line now determines a [linear transfer](VOAProof/GroundTransfer.lean) from known operators to candidate operators.
5. **Lift from the bottom to the entire module.** Act simultaneously on a basis of the known ground space and one nonzero candidate ground vector. [Twisted associativity](VOAProof/JointSpan.lean) reduces any sequence of actions to a linear combination of single modes on this tuple. The transfer prevents such a combination from killing the entire known basis while returning the candidate vector unchanged. [JointSimple](VOAProof/JointSimple.lean) turns this inability to separate the modules into an isomorphism. Keep a tuple with as few nonzero known coordinates as possible while its candidate coordinate is nonzero. Any surviving known coordinate determines the candidate coordinate by minimality. Simplicity makes that correspondence bijective.

This proves [uniqueness of the twist and the optimal destination](VOAProof/InversionUnique.lean). In particular the proof never assumes that the candidate ground space has dimension 4,096.

## How many symmetries remain to consider?

Although Leech has infinitely many continuous symmetries, only **finitely many choices up to conjugacy** can lead to a theory without currents. The proof keeps track of the scalar on each charged line.

1. A current measures charge. The [joint readings](VOAProof/LeechAction.lean) distinguish lattice points. A symmetry permutes the readings additively and preserves the first energy at which each occurs. That energy is half the squared length. We obtain a lattice isometry $s$ and a scalar on each lowest line. A fixed nonzero lattice vector would give a surviving current.
2. Follow a lattice vector around one period of $s$. Its orbit sum is fixed, hence zero. Multiply the successive lifts in order in the twisted group algebra. The result has charge zero and is a nonzero scalar. Applying the symmetry rotates the factors, except for a possible scalar on the returning first vector. A cyclic rotation preserves the product because the product is central and every factor is invertible. Thus the returning scalar is one. [The order upstairs is exactly the order on the lattice](VOAProof/LeechPeriod.lean).
3. For two lifts of $s$, the ratios of their scalars form a character. Regard it as a character on the image of $s-1$, which is injective. Nonzero complex numbers have roots of every positive order, so the character extends to the whole lattice. [Rescaling by this character](VOAProof/LeechLifts.lean) conjugates one lift to the other.
4. A lattice basis has just finitely many possible images of the prescribed lengths. Moonshine already has finite symmetry. [Changing coordinates](VOAProof/MoveCoordinates.lean) transports the full cyclic rule, even for powers that fail to generate the cyclic group.

[The finite reduction](VOAProof/FiniteSources.lean) is an equivalence. The remaining local questions can be asked for one representative of each relevant lattice action and for the finite group of Moonshine symmetries. The proof chooses representatives abstractly. It leaves open the classification of the resulting extensions.

## Why one sector determines a cyclic extension

Suppose two strongly rational theories contain the same fixed algebra $U$ for symmetries of period $n$. Choose a primitive $n$th root of unity $a$. Assume we can match the $a$-eigenspaces as modules over $U$. In fact, a single **nonzero intertwiner** suffices. We need no multiplication table between the other sectors. Here is the argument in [CyclicRigidity](VOAProof/CyclicRigidity.lean) and [OneIntertwiner](VOAProof/OneIntertwiner.lean).

**Multiply subspaces in pairs.** Inside the direct sum of the two theories, let $X*Y$ span the pairs obtained by applying the same mode in both coordinates to elements of $X$ and $Y$. The two ordinary products are independent. The choice of mode ties the two coordinates together. This operation on subspaces is [associative](VOAProof/JointProducts.lean). In Jacobi, take the middle index large enough to kill the reversed term. The two remaining sums are triangular in opposite indices. Descending from truncation in each direction gives both inclusions.

**Choose a partner.** Write $U$ for the graph identifying the fixed algebras and $X$ for the graph on the generating sector. A nonzero vector in one phase generates that phase under the fixed modes. This follows by projecting the single-mode span in the full simple theory. It explains why a nonzero intertwiner is bijective. Choose a functional detecting one homogeneous vector of $X$. The two invariant forms represent it in the opposite phase, by duality in a single finite weight and projection. Invariance moves a mode across the pairing. This shows that multiplying $X$ by the [chosen pair](VOAProof/PrimitiveMatch.lean) lands in $U$. Close the pair under the fixed actions on both sides to get $Y$. Associativity and the same spanning argument give $X*Y=U$.

**Go once around the cycle.** The paired powers satisfy $X^n*Y^n=U$. Both powers project onto both fixed algebras. If a pair in $X^n$ vanishes on one side, multiply by a pair from $Y^n$ with the vacuum on the other side. The result lies in the fixed graph, so both sides vanish. Consequently $X^n$ itself is a graph. Its partner for the vacuum has weight zero and is a nonzero multiple of the vacuum. Acting by $U$ gives the whole graph. This is the [single scalar](VOAProof/ReturnLine.lean) left after a complete turn.

**Remove the scalar.** Rescale the second coordinate of $X$ by an $n$th root of the inverse scalar. Now $X^n=U$. The sum of all powers is a subalgebra projecting onto both theories. A nonzero kernel on either side would contain an isolated vacuum by simplicity. Averaging over the cyclic action would place that isolated vacuum in $U$, which is impossible. Thus the [sum is the graph of a conformal isomorphism](VOAProof/CyclicGraph.lean).

**Apply this to the actual rule.** For a generator, the selected part of a twisted module is precisely its integral weights. [FirstSector](VOAProof/FirstSector.lean) allows either theory to label its phases by any primitive root. [GeneratorTest](VOAProof/GeneratorTest.lean) proves two consequences.

* For a given first twisted module, all qualifying targets are isomorphic, including at composite order.
* For each of the finitely many source symmetries, it suffices to place every realized current-free first sector in Moonshine. This means identifying a fixed algebra there and giving a nonzero map of its modules into a primitive phase. The criterion is also necessary.

## How many destinations can one turn have?

Fix the starting theory $V$ and the turn $g$. The bound is surprisingly independent of the order of the turn. The number of inequivalent destinations is at most

$$\dim_{\mathbb C} V/C_2(V), \qquad C_2(V)=\operatorname{span}\{a_{-2}b\}.$$

Here is the idea of the proof. Take any finite list of distinct irreducible twists for the same turn. In each choose a lowest-energy vector and a linear functional reading off one coordinate on that level. Apply the same mode to all the vectors, then record the readings.

1. **The readings distinguish every entry.** By [twisted Jacobi](VOAProof/FractionalIterate.lean), the span of simultaneous single-mode outputs is stable under further modes. If one coordinate could never be isolated, a minimal dependence would give an intertwiner between two different irreducibles. Thus [every tuple of readings is possible](VOAProof/TwistSeparation.lean) by linear combinations. Only energy-preserving modes contribute.
2. **A finite supply of states suffices.** In [a second use of Jacobi](VOAProof/TwistDescent.lean), choose indices so both ordered products vanish on the lowest level. This expresses the readings of $a_{-2}b$ in terms of readings of lower weight, with the same coefficients in every twist. Lift a homogeneous basis of the quotient and induct on weight. Its lifts already supply all the readings. This step matters because the original readings need not vanish on $C_2(V)$.
3. **Count.** The number of independent coordinates is [at most the dimension of the quotient](VOAProof/TwistBound.lean). Each realized first twist gives at most one destination by cyclic rigidity. Finally there are only finitely many relevant turns up to conjugacy at Leech and Moonshine together.

[The resulting finite set](VOAProof/FiniteTargets.lean) contains Moonshine. Its finiteness proof produces neither a list of representatives nor the isomorphisms needed to show that it has size one.

## Reading the twisted weights from 24 angles

Take a turn of order $N$ at Leech that leads to a theory without currents. It cannot fix a current, since that current would survive in the new theory. Diagonalize the turn on the 24 currents and write its eigenvalues as $\exp(-2\pi i r_j/N)$ with $0<r_j<N$. Repetitions count.

The entire **set of occupied weights** in the generator twist is

$$
h+\frac{1}{N}\left\{\sum_{j=1}^{24} m_j r_j\ :\ m_j\in\mathbb{Z}_{\geq 0}\right\},
\qquad
h=\frac{1}{4N^2}\sum_{j=1}^{24} r_j(N-r_j).
$$

This describes which levels are occupied. It leaves their dimensions unspecified. [The proof](VOAProof/ExactSpectrum.lean) works directly with the twisted Jacobi identity, including for a twist given abstractly.

* **Where the first level sits.** Pair each current in an [eigenbasis](VOAProof/EigenFrame.lean) with its dual. On a vector killed by all positive current modes, two ordered products in Jacobi vanish. The remaining terms give the contribution of that pair to the energy. [Summing over the basis](VOAProof/TwistEnergy.lean) gives $h$ because the quadratic stress tensor is the conformal vector.
* **Why every listed level occurs.** A creation operator adds $r_j/N$ to the weight. Its partner lowers the weight, so enough applications give zero. Their commutator is a nonzero scalar. [Commuting the creator past successive powers of the lowering operator](VOAProof/TwistRaise.lean) proves it cannot kill a nonzero homogeneous vector.
* **Why there are no others.** Above $h$, some positive current mode must act nontrivially by the first argument. Its drop is at least $1/N$. The pairing [supplies the opposite rotation](VOAProof/OppositePhase.lean), so the drop itself is a sum of listed increments. Repeating reaches $h$ in finitely many steps.

[Every integral level of a generator twist survives](VOAProof/SectorGap.lean) with its energy unchanged. Thus $Nh$ is a positive integer by the move rule, and $N-Nh$ cannot be a sum of the $r_j$, even the empty sum. When a phase has $r_j=1$ this forces $h>1$. The distinction matters for comparison with [Carnahan’s condition on the lowest energy](https://arxiv.org/abs/1707.02954).

There is also a [sharp upper bound](VOAProof/EnergyBounds.lean). Each summand in $h$ is at most $1/16$, so $h\leq 3/2$. Equality requires every direction to turn halfway. The induced lattice action then squares to the identity, and the lift has the same order. [This is precisely the order-two case](VOAProof/LeechEnergy.lean), where we have already proved recognition. Any outstanding Leech case has $h<3/2$.

### Why just five primes appear here

Suppose the order is a prime $p$. The [trace on currents is integral](VOAProof/CurrentTrace.lean) because the turn acts on an integral lattice. Write that trace as a sum of nontrivial $p$th roots of unity with multiplicities. The roots sum to $-1$ and are [linearly independent over the rationals](VOAProof/PrimePhases.lean). Every multiplicity must therefore be the same. So $p-1$ divides 24.

[Lean checks](VOAProof/PrimeEnergy.lean) that the only possibilities are **2, 3, 5, 7 and 13**. Summing the quadratic energy gives $h=1+1/p$. Every nontrivial phase occurs, so the [occupied levels](VOAProof/PrimeLevels.lean) are exactly

$$1+1/p,\quad 1+2/p,\quad 1+3/p,\quad\ldots$$

For example, an order-three turn has twelve directions of each nontrivial phase. It starts at $4/3$ and reaches weight two after two increments of $1/3$. These calculations constrain a possible Leech turn. They do not construct its extension or identify its multiplication with Moonshine.

## How little of the multiplication would identify Moonshine?

Take any realized generator twist. Choose **one** nonzero vector $x$ of integral weight $d$, and a linear functional $f$ with $f(x)=1$. In the prime Leech cases one may always take $d=2$. For every homogeneous fixed state $u$ of weight $b$, record the scalar

$$u\longmapsto f\big(u_{b-1}x\big).$$

[Lean proves an equivalence](VOAProof/TwistReading.lean). The destination is Moonshine exactly when the fixed algebra can be identified with the fixed algebra of a cyclic symmetry there, with a vector $y$ of the same weight in a primitive phase and a normalized functional giving the same readings. The test concerns one function on the whole fixed algebra. Evaluating it at a single state would be insufficient.

Why does that work? Project each functional to weight $d$. Now every other mode has zero reading by degree. Take the [span of pairs](VOAProof/SharedReading.lean) obtained by applying corresponding modes to the two vectors. Jacobi makes this span stable under further fixed modes. If it contained a nonzero pair $(0,t)$, simplicity of the phase would give $(0,y)$, contradicting the common reading and its normalization. So the span gives a [well-defined linear map](VOAProof/ReadingRigidity.lean). It intertwines the fixed algebra, and cyclic rigidity recovers all the multiplication.

### Why one Leech symmetry has at most one current-free destination

Fix a Leech symmetry $g$ that gives a current-free target. It fixes no nonzero current. Write $\Lambda$ for the Leech lattice and use $g$ also for its action on charges. The quotient

$$A=\Lambda/(g-1)\Lambda$$

is [finite](VOAProof/ChargeCharacters.lean). A character $\chi$ of $A$ multiplies the states of charge $a$ by $\chi([a])$. This change of coordinates commutes with $g$. Given two irreducible lowest-weight twists, apply all these changes to each of them. **The two families have a member in common up to isomorphism.**

Here is the argument. In each original twist choose a ground vector $x$ and a functional that reads $1$ on $x$ and vanishes at other energies. Carry both along with every change of coordinates.

1. **Average a reading over the characters.** For a state of charge $a$, each reading of a mode on $x$ picks up a factor $\chi([a])$. Unless $a$ belongs to $(g-1)\Lambda$, the sum vanishes by character orthogonality.
2. **Compare the surviving charges.** Write $E_a$ for the bare state of charge $a$. The leading term of $E_a E_{-a}$ is a nonzero multiple of the vacuum. The [propagation argument](VOAProof/ChargePair.lean) implies that the tuple of vacuum readings lies in the line spanned by the readings of the product of the two ground operators. Thus these product readings agree and are nonzero. Replacing $a$ in the first factor by $ga$ changes its ground operator by a common scalar, by the twisted mode support rule. Taking the leading term again gives agreement at charge $ga-a$. [Removing oscillators](VOAProof/InvariantWords.lean) extends agreement to all states in that charge space.
3. **Separate the families.** If they were disjoint up to isomorphism, [simultaneous irreducibility and Jacobi](VOAProof/SeparateFamilies.lean) would give a linear combination of single modes returning every chosen vector in the first family and killing every chosen vector in the second. The sums of the readings would be $|A|$ and zero. Steps 1 and 2 [prove they are equal](VOAProof/RotationFamily.lean). Repetitions within a family cause no difficulty.

The main point in step 2 is why the ground product controls the leading term. Test a linear relation among the ground readings. Call a vector invisible if every mode of the first field on it satisfies that relation. The current commutator makes invisibility stable under creation operators. Applying lowering operators to the second field gives earlier levels. The [energy identity modulo the invisible subspace](VOAProof/RelativeLevel.lean) then propagates invisibility to every level. [Twisted Jacobi](VOAProof/ReverseIterate.lean) transfers the relation from ordered products to their iterates.

Changing coordinates only relabels the common fixed algebra. [Cyclic rigidity](VOAProof/TwistOrbit.lean) now identifies the targets. The argument allows a change of coordinates on the source when matching twists.

One version of the comparison is [OrbitCases](VOAProof/OrbitRoute.lean). For each relevant Leech symmetry that occurs, choose **one** irreducible lowest-weight twist. It need not have been used to build a target. Find a copy of the fixed algebra in Moonshine and match the normalized reading as a function of all homogeneous fixed states. Alternatively, exhibit one construction of Moonshine using that symmetry. The comparison for turns starting at Moonshine still ranges over realized generator twists.

### Why one construction covers an entire lattice class

Suppose a Leech move removes the currents. Forget the twisted states, the choice of lift and the coordinate system. Even forget which generator of the cyclic group of lattice isometries we used. **What remains still determines the destination.**

The delicate step is [changing the generator](VOAProof/ChangeGenerator.lean). Write $n$ for the order and replace $g$ by $g^k$, where $k$ is prime to $n$. Sector $i$ of the new construction uses the old sector $ki$ modulo $n$. Replace the primitive root $ζ$ labelling the target by $ζ^k$. The target vectors and their multiplication stay exactly as they were.

For composite $n$, some sectors select the fixed space of a lift $r$. In the new indexing we use $r^k$. Raising this lift to the power $i$ gives the prescribed rotation because $r^n=1$. Its fixed space stays the same because an inverse to $k$ modulo $n$ recovers $r$ from $r^k$. This is where coprimality matters.

Every change of lattice coordinates preserving the form lifts to the Leech theory. Any two lifts of the same fixed-point-free action are conjugate by a character. Combining these facts with uniqueness for a single turn gives [the class theorem](VOAProof/LatticeTurns.lean). Once one construction removes the currents, **every** admissible construction in that lattice class has the same destination.

This is the equivalence relation used in [Carnahan’s classification](https://arxiv.org/abs/1707.02954). The [catalogue criterion](VOAProof/ClassRoute.lean) separates two tasks. On the Leech side, exhibit one Moonshine construction per relevant lattice class and prove coverage. On the Moonshine side, we can again change generators and conjugate, but we must still identify all current-free targets for each representative. The criterion does not supply either catalogue.

### How far up the multiplication table must we look?

Here is a second approach to recognition that applies to both kinds of turn. It uses a finite amount of multiplication data in each candidate. It does not require finding a fixed algebra in Moonshine.

**Finite comparison theorem.** Let $V$ and $W$ be strongly rational theories with equal dimensions in each weight. Take $d\ge 2$ such that every state of $V$ above weight $d$ belongs to $C_2(V)$, the span of the products $a_{-2}b$. Then $V$ and $W$ are isomorphic exactly when the following [finite table](VOAProof/FiniteTable.lean) can be filled in.

Choose linear maps from the weight spaces of $V$ to the corresponding spaces of $W$ through weight $2d-1$. Match the vacuum and conformal vector. Check two kinds of entries on homogeneous basis vectors $a,b$ of weights $i,j$.

| Product to preserve | Range to check |
|---|---|
| $a_k b$ | $i,j\le d$ and $0\le k<i+j$ |
| $a_{-2}b$ | $d<i+j+1<2d$ |

Even invertibility follows. In Lean each row is expressed as the graph of a map. It suffices to require that rows cover the source through weight $d$. The second line of the table then forces coverage in the higher rows.

*Proof.* Pair states of weights at most $d$ with their proposed images. Form linear combinations and close the pairs under negative modes. The $C_2$ condition gives every first coordinate by induction. Through weight $2d-1$ that induction can use the table itself. Thus the singular products of the starting pairs also lie in the span. This explains the upper limit, since two inputs of weight $d$ can produce weight $2d-1$ at mode zero.

[Jacobi propagates closure](VOAProof/TableClosure.lean) to all modes. Induct on the sum of the two input weights. When the first input is a negative product, expand the iterate. When the second is a negative product, commute the mode through it. In either case the products still to be checked have smaller total input weight. Multiplication by the vacuum at mode $-1$ can be removed before doing this.

Only the paired vacuum survives at weight zero. The states paired with zero form an ideal on the first side. Simplicity forces it to vanish, since it lacks the vacuum. Now compare dimensions in each weight. The paired space projects onto the first side and injects into the second, so both projections are bijective. This gives the [full conformal isomorphism](VOAProof/TableGraph.lean).

Apply this with Moonshine on the first side. Its proved $C_2$-cofiniteness supplies one common $d$, and the character calculation supplies the dimensions. [Lean proves](VOAProof/TableRoute.lean) that the remaining recognition assertion is equivalent to filling the tables for the finite set of candidates. Neither an explicit numerical cutoff nor an enumeration of that set is supplied by the finiteness proof.

### Why the sign involution leads back to Leech

The construction of Moonshine gives an involution $s$. It fixes the part inherited from Leech and negates the new twisted part. Suppose a move using $s$ exists. Let $h$ be the lowest energy in its generator twist. A second use of the weight-six calculation gives

$$(h-1)(124h^2-310h+192)=0.$$

The rule for a move requires $h=a/2$ for an integer $a$. The second factor becomes $31(a-2)(a-3)+6$, which is positive at every integer. Thus **the lowest energy must be one**. All integral states in this twist survive the move. The destination has currents. The current classification leaves only Leech, since a semisimple current algebra would have contributed a fixed current on the Moonshine side too.

Here is where the cubic comes from. Choose a ground vector and a functional reading $1$ on it. For a homogeneous source state, write $F$ for the resulting matrix coefficient of its energy-preserving mode, extending by linearity. The [Virasoro calculation](VOAProof/SignEnergy.lean) gives the same value $h(124h^2-434h+374)$ on the weight-six combination used earlier. We can evaluate it a second way.

For $x$ of weight two put $P(x)=x_{-3}x+2x_{-2}x+x_{-1}x$. On the fixed part, $F(P(x))=0$. On the odd part, the half-integer shift in [twisted Jacobi](VOAProof/OddReading.lean) gives

$$F(P(x))=\frac{F(x_3x)}{512}-\frac{F(x_1x)}{128}.$$

Mixed terms drop out. Write $\pi_-$ for projection onto the odd part, and represent $F$ on weight two by a vector $z$ using the invariant form. The quadratic reading is represented by the operator

$$D=\left(\frac{1}{512}I-\frac{1}{128}L_z\right)\pi_-,
\qquad L_z(x)=z_1x.$$

The [rational Griess calculation](VOAProof/SpinTrace.lean) gives traces $98304$ for $\pi_-$ and $16384h$ for $L_z\pi_-$. Since $D$ kills the conformal vector, [averaging over the symmetry group](VOAProof/TraceAverage.lean) acts by a scalar on its orthogonal complement. With the same normalization as the shell calculation, the scalar is $\operatorname{tr}D$. The [shell identities](VOAProof/TraceShell.lean) therefore give $192-128h$ for the same reading. Equating the two evaluations gives the cubic.

[Lean proves this for the entire conjugacy class](VOAProof/SignRoute.lean). We also have [an actual move for every member of the class](VOAProof/SignClass.lean). The construction works because [every order-two move has a reverse](ChargedSectors.md#why-every-order-two-move-has-a-reverse).

[The converse](VOAProof/RecognizeSign.lean) holds for involutions. Reverse a move from Moonshine to Leech. Its Leech symmetry must act by inversion on the currents. Align it with lattice inversion and identify the extension using uniqueness of the twisted module. The identification carries the common fixed space onto the usual even part of Moonshine. An involution here is determined by its fixed space, so this very identification conjugates the original involution to the sign change. In particular, among Moonshine involutions admitting a move, the non-Fricke ones form exactly the sign class. This uses no classification of Monster involutions.

## How a finite list of numbers identifies a twisted module

There is another way to compare models, particularly useful when the source is Moonshine. Look only at the very lowest space of a twisted module. Each fixed homogeneous state of weight $d$ acts there by its mode $d-1$. Record the trace divided by the dimension of the lowest space.

**Why should an average remember the whole module?** Suppose two simple twists are inequivalent. Lay out a basis of each lowest space in one long row. Apply the same linear combination of modes in every column. [Lean proves](VOAProof/SeparateBlocks.lean) that we can keep the entire first basis unchanged and send the entire second basis to zero.

Here is the reason. Take a smallest set of columns on which the requested values cannot be attained. It has a column from each side. Meet all the requests except the first of these two, then all except the second. Subtraction gives a row supported on the two selected columns within that set. Any way of changing just one of them would let us correct the corresponding error by simplicity. So on the subspace vanishing at the other columns, either of these two entries determines the other. The resulting linear map intertwines all modes, by the single-mode spanning argument. It identifies the two simple twists, a contradiction.

The normalized traces on the two bases now read one and zero. Modes changing the weight do not contribute. A weight-preserving mode of a nonfixed eigenvector vanishes by phase support. Thus a fixed state must distinguish the traces.

Finally, [twisted Jacobi](VOAProof/GroundAction.lean) reduces a $C_2$ product on the lowest space to smaller weights, uniformly across models. Above a cutoff every state is such a sum. It suffices to take a basis of the fixed states in each weight below the cutoff. [The resulting vectors](VOAProof/FiniteTraces.lean) agree exactly when the two twists are isomorphic. The cutoff depends only on the source. The earlier bound on inequivalent twists shows there are finitely many vectors for each turn.

There is a stronger result for every source in this graph. The finite list of trace vectors for a given symmetry has **at most one entry**. The [proof by rescaling the equations](Traces.md) uses both $C_2$-cofiniteness and holomorphicity. In particular, the Moonshine comparison can use any single reference for a realized symmetry. No comparison of trace values is needed.

## Two modes back to the vacuum

For every realized Fricke move, [two leading coefficients](ChargedSectors.md#two-leading-terms-suffice) of the known operations take a lowest vector back to the vacuum. Lean also checks why the added oscillator terms leave both coefficients unchanged. This gives the pairing needed for reflection once the common fields realize these actions and satisfy the grading and exchange conditions.

The [three-point construction](ChargedSectors.md#reading-a-product-in-a-third-direction) uses the invariant forms to read the known products in another direction. Lean constructs the coefficients on every twist row and proves uniqueness, nonvanishing for each nonzero input pair, a recurrence between consecutive weights and [Jacobi even when both ordinary insertions move](ChargedSectors.md#both-ordinary-insertions-can-move). The identity acts within one twist row. After changing coordinates on both inputs and the output, [one extreme term](ChargedSectors.md#why-the-two-input-sums-cannot-cancel) proves that the series still detects every nonzero homogeneous pair in the prescribed phases. The resulting [return modes](ChargedSectors.md#return-modes-on-an-actual-row) obey the weight, translation and lowering laws. General products between twist rows and their composition remain open.

## A shared algebra for odd Leech turns

For every odd-order Leech move with a current-free destination, Lean now finds the **same fixed algebra** inside that destination and Moonshine. If the turn has order $n$, the two symmetries fixing this algebra have order $2n$. The [signed count of returning lines](OddLeech.md#why-the-excess-is-one) leaves just nine candidate orders, $3,5,7,9,13,15,21,25,33$. At every one the mixed twist, if it exists, has exactly the energy needed for a reflection. For order three this is $5/6$. If a good cyclic move for the mixed turn exists, [its destination must be Leech](OddLeech.md#what-a-mixed-move-would-force). Lean verifies the hypotheses on this mixed turn. [One middle sector of the reverse construction](OddLeech.md#two-ways-to-identify-the-complementary-module) would suffice once the forward move exists. The [common algebra argument](OddLeech.md) explains the construction and the remaining problem of matching the moving pieces.

[Why the ordinary output suffices](ChargedSectors.md#why-the-ordinary-output-suffices) proves that the remaining multiplication test on each column needs only two moving insertions, one order of multiplication and the component returning to the original theory. For the [odd Leech comparison](VOAProof/MovingMiddle.lean) this test on just the middle column suffices once the forward mixed move is constructed. [Tensor cancellation](OddLeech.md#a-tensor-construction-of-the-missing-products) proves the test given a suitable realization and comparison of the ordinary rows and returns. [A further reduction](OddLeech.md#using-only-the-two-ordinary-algebras) requires presentations only for the two original algebras, along with the ordinary tensor correspondence. Those hypotheses remain open. [Exchanging two opposite pairs](ChargedSectors.md#exchanging-two-opposite-pairs) proves an ordered multiplication identity for the outgoing and return fields on the original row. [The full descendant argument](ChargedSectors.md#removing-all-four-quasi-primary-restrictions) allows every homogeneous state in the four prescribed phases, with the same cutoff.

[The remaining tests](ChargedSectors.md#why-every-order-two-move-has-a-reverse) involve only journeys through **three distinct rows**, ending at the original row. Lean proves that these tests are equivalent to the full column identity. There are none at order two. This gives unconditional reversal at order two, including a construction of the return from Moonshine to Leech.

<a id="what-still-needs-proof"></a>

## Scope and alternative proofs

The [full proof](QuietChecks/README.md) uses subdivision into prime steps and a reflection that interchanges two extensions. [Cyclic regularity](QuietChecks/UseLogarithmic.lean) lets us apply the ordinary module theory at every step. The [one-class argument](QuietChecks/SharpFromAxes.lean) identifies the group. Neither of the older finite enumerations of possible symmetry orders is required.

The quantifiers matter. The conclusion about every successful path starts at **three copies**. It concerns [these cyclic moves](VOAProof/Orbifolds.lean) and conformal isomorphism. The conclusion is confined to this family. The [paper](PaperProof.md) compares the moves with the usual classical orbifold construction. That comparison is a mathematical argument for human review. The formal proof works directly with the edge predicate. It identifies the group with `MonsterGriess.AutO`. It does not calculate the group order independently.

The older approaches below have their own open subproblems. None is a premise of the final theorem.

- **Moonshine recognition beyond the optimum.** [GridRoute](VOAProof/GridRoute.lean) separates the two questions. For each realized Leech turn of order 3 through 78 in the finite list of representatives, find the fixed algebra inside Moonshine and match one weight-two matrix coefficient on all its homogeneous states. For Moonshine itself, identify each current-free successor outside the sign conjugacy class. [Carnahan’s 51 constructions](https://arxiv.org/abs/1707.02954) are relevant to the first question. Lean proves the [numerical conditions](Energy/README.md) and shows that one matching first sector per applicable class suffices. For odd orders, [one route through the mixed turn](OddLeech.md#how-little-of-the-reverse-construction-is-needed) now requires a forward move and the indicated column of fields. Another route for all nine odd orders uses fields, connecting maps and a single Zhu span condition on the neutral part, using opposite charges. At order three these are [data at order six](OddLeech.md#a-construction-target-at-order-six). The [two-arrow reduction](VOAProof/SixRoute.lean) constructs four of the six arrows from the given row and pairing data. It leaves the two interior arrows, their compatibility, the underlying rows and identifications, and the stated comparison tests. [Transversality](OddLeech.md#using-transversality) removes the separate mixed regularity test given the stated ordinary models and plus comparison. The newest [odd-order criterion](OddLeech.md#one-tensor-theorem-would-cover-every-odd-order) uses ordinary tensor theory for the indicated strongly finite fixed algebras. That correspondence and the general even-order identifications remain open.
- **The reflection construction.** [ReturnCriterion](VOAProof/ReturnCriterion.lean) removes every return to Leech from the comparison. For each realized Moonshine symmetry whose first twist has **no** current, the [weight theorem](VOAProof/NoZero.lean) now gives the exact Fricke weight. [Reading a symmetry at two temperatures](Temperature.md) explains how to read it from a modular function. [Can the Moonshine function vanish at zero?](ZeroCusp.md) proves the missing nonvanishing statement. By [the Fricke test](VOAProof/FrickeLaw.lean), we need compatible projective fields with the specified summands only for realized Fricke symmetries outside the sign class. Lean builds the ambient algebra from such fields and proves the destination comparison. [AxisLocality](VOAProof/AxisLocality.lean) gives an alternative that derives the diagonal exchange law and the opposite pairing from tests on the axes and a path to the vacuum. Lean now [constructs a single opposite-row intertwiner](ChargedSectors.md#one-product-meets-all-three-tests) that gives both singular coefficients, respects the phases and recovers all the prescribed returns. The [two leading products](ChargedSectors.md#two-leading-terms-suffice) give the path when those actions are realized. The [return and outgoing operators](ChargedSectors.md#why-the-full-jacobi-identity-holds-over-the-common-algebra) now obey Jacobi over the fixed algebra. A [finite calculation](ChargedSectors.md#recovering-the-interior-products) now gives [fields on whole columns](ChargedSectors.md#a-field-on-the-entire-column). Any compatible action with the specified returns and grading must equal these fields. Lean proves [exact recovery of the returns](ChargedSectors.md#do-the-new-fields-give-back-the-original-readings), full Jacobi on the first column and Jacobi for two fixed inputs on all columns. The joint identities for three distinct rows remain open. [The explicit charged construction](ChargedSectors.md#what-the-reflection-still-needs) supplies the vector space, currents and embeddings. Its projective multiplication and conformal laws remain open.
- **The separate generation question.** The [one-class argument](QuietChecks/README.md#the-optimal-route-with-the-rational-monster) proves that every rational symmetry lifts. This gives the [sharp theorem](QuietChecks/SharpFromAxes.lean) with the specified rational group. The older [generation route](VOAProof/Bridge/WithGeneration.lean) uses a stronger matrix statement. Its [final import](VOAProof/WithCFSG.lean) is still awaiting local verification.

See the [earlier construction notes](VOAProof/README.md), [elementary calculations](Elementary.md) and [compiler transcript](VOAProof/verification.txt). An axiom report checks proof dependencies. Always read the theorem type too, since explicit hypotheses do not appear in that report.

## Reproduce

For the full theorem use the [joint replay instructions](QuietChecks/Replay.md). The check was incremental and used combined compilation units from three projects, now included in this repository. The 630 local sources were regenerated and their import names compared with the compiled modules. A fresh build of the entire dependency tree has not been completed.

### Earlier main development

The [combined verification record](VOAProof/verification.txt) covers 1091 local modules with Lean 4.35.0-rc3. It printed 2069 axiom lists. The record includes incremental checks. Several earlier modules gained stronger lemmas with the original interfaces preserved. The unchanged downstream files retain their previous reports pending a fresh build. The [audit](VOAProof/audit.py) found only standard Lean dependencies in those lists. The transcript includes some nonfatal style and deprecation warnings. The optional `WithCFSG` adapter is outside this count.

Install Git, Python 3 and [elan](https://github.com/leanprover/elan). From this repository run

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
./VOAProof/verify.sh ./Lean_VOA endpoint
```

The [mirror transcript](VOAProof/Bridge/verification.txt) covers the earlier version before the odd-order comparison. A fresh combined rebuild, including the mirror and the latest additions, is pending. To check the current sources, replace `endpoint` by `mirror`. This checks the same proofs alongside the rational group comparison. LeanVOA maintains two copies of some Griess modules. The [staging script](VOAProof/Bridge/stage.py) redirects three imports in temporary copies so the two proofs share the very same types. The verification record combines compiler output from the main pass and supplementary modules in dependency order. The audit checks coverage across the combined record.

The build uses the upstream toolchain and can take substantial time and disk space. The separate `cfsg` mode is much larger. Use a case-sensitive filesystem for the pinned CFSG checkout. In commit `5437cdc3`, the Baby Monster certificates distinguish `Fu/data/W.bin` from `w.bin` and `Max2/data/R4.bin` from `r4.bin`. On a case-insensitive volume the local build attempt kept the lowercase blobs in place, extracted the uppercase blobs with `git show HEAD:<path>` under distinct names, and changed the corresponding file references in `Fu/Data0.lean` and `Max2/Data2.lean`. No certificate contents were changed. This workaround is confined to the external checkout. Some upstream certificate readers resolve data paths from the working directory. If running the bridge from `MoonshineCFSG`, make the dependency’s `CFSG` and `Certificates` directories visible there under those names. Relative symlinks to `../.lake/packages/cfsg/CFSG` and `../.lake/packages/cfsg/Certificates` work in the v1.1 layout.

## Acknowledgments

This project builds on [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. LeanVOA supplies the Moonshine construction, Zhu modularity and the finite automorphism theorem used here. The argument for opposite charges also builds on [LeanVOA’s rank-one lattice reconstruction](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Classification/COne/LatticeReconstruction.lean). The adapted root-space, weight-enumerator, charge-recursion and integral-spectrum arguments carry their original notices and [license](VOAProof/LeanVOA-LICENSE.txt).

## Agent acknowledgment

Mara Alexeev asked why the Monster should exist and whether an explanation could be proved in Lean. OpenAI’s Codex helped turn that question into the precise problem about cyclic moves studied here. The agent examined the literature and existing formalizations, developed proof arguments, wrote and revised the Lean code, ran the checks, and prepared the exposition. Its contributions include the optimal route argument, the analysis of the Moonshine function at cusp zero, and the proof that a reflection matching the twisted sector cannot extend to the original algebra. Further work classified the possible odd Leech spectra, found the two leading modes returning to the vacuum and constructed the three-point tensors on the actual twist rows. The agents also proved noncancellation and Möbius covariance of the return modes and removed the separate finiteness test from the odd Leech comparison. They developed the descendant coordinate change, reconstructed the entire column of candidate products from finitely many readings at each weight, and proved that the fields recover every prescribed return. They also proved cyclic C₂ descent and the irreducibility of each column conditional on joint Jacobi. By comparing four-point products on all descendants they reduced the remaining column identities to three distinct rows and proved unconditional reversal at order two. They constructed the inverse twisted module and the product of opposite rows and computed its singular terms on the Fricke ground pair. They proved that the same normalization recovers every prescribed return and respects the phases. They constructed both oscillator actions, identified the exact highest spaces and related the remaining extension of the fields to the full route. Another part of the collaboration develops the tensor products needed for the odd Leech comparison. After Mara requested a paper proof first, the agents developed and reviewed a shorter argument by subdivision into prime moves and a single reflection. They derived the separate torsion residue equations and formalized the modular pairing, zero period, Fourier coefficient extraction and deduction of the lowest weight under explicit hypotheses. They verified the expansions for the actual Weierstrass function and developed an alternative paper derivation of the inversion law from three holomorphic extensions. They reduced this to one mixed tensor cube and checked the resulting inversion theorem in Lean under explicit trace hypotheses. They also found and reviewed a shorter calculation using the two original endpoints and the fusion eigenvector theorem. They developed a paper proof of cyclic regularity and a reconstruction of the module table. A separate AI agent reviewed these arguments. Lean checked the grading operator on arbitrary objects, the natural Fourier projections and the spanning assertion for the constructed twisted sample, each with its stated hypotheses. They shortened regularity to a splitting argument using one vacuum summand. Independent AI review suggested moving the projection across the contraction, which avoids any simplicity assumption on the partner. Lean checked that calculation, its application to the horizontal products, and positivity by induction under explicit occurrence and regularity hypotheses. They used the pinned modular representation to recover the ordinary table from a single source row, proved the actual phase decomposition and separation, and combined the subdivision and reflection proofs through the full conditional goal. They developed the simple translate argument with independent AI review. The separate subdivision and reflection agents supplied the localized sign and divisor construction and the rank-one reflection, respectively.

The joint Lean proof now constructs both axes in the order required for reflection. The agents proved the ordinary induction argument, applied the two vacuum theorems to the same family, and combined the comparison proofs over one shared base. They discharged both ordinary inputs with the same associator and braiding. The reflection team proved the rational group identification by lifting one conjugacy class, with help on the positive form and the Ising sign. The route agent joined that proof to the optimal route in Lean. The route agent applied the genus-one theorem to the precise family used for detours and traced the proof dependencies to omit two finite enumerations. The subdivision agent independently reviewed the fixed-algebra argument. The route agent formalized cyclic regularity, combined the proofs in one environment, checked the final theorem types and axiom dependencies, and prepared the replay materials.

After the original proof, an independent AI referee checked the formulation, paper argument and scope. The route agent simplified the comparison of cyclic moves, added the conjugacy consequence on paper and proved the stronger passage theorem in Lean.

The project record identifies **OpenAI GPT-6.2 Astra** (`gpt-6.2-astra`) for the proof work. It records Codex Desktop with CLI version `0.174.0-alpha.17`. A second agent using the same model developed the common fixed algebra for odd Leech turns, the mixed energy proof and the reduction of the reverse comparison to one column of fields. No finer model snapshot identifier is recorded. This attribution covers the work in this repository. The underlying libraries and mathematical results have their own authors.

The agents developed and checked the argument with Lean. The [final result](QuietChecks/monster-verification.txt) has no remaining hypotheses. The AI reviews recorded here do not constitute independent human refereeing.

### Project timeline

All times are Eastern Standard Time (UTC−5). Elapsed time includes pauses and computation.

| Project record | Timing |
|---|---|
| First research question | December 7, 2026 at 21:24:21 |
| Lean formalization requested | December 7, 2026 at 21:35:10 |
| Full Lean theorem checked, proof commit `8a89585` | December 9, 2026 at 01:58:31 (UTC−05:00) |
| Total elapsed time to completion of the formal proof | **28 hours, 34 minutes, 10 seconds** |

The end time is the recorded completion of the final Lean module. Subsequent source audits, documentation, independent review and publication work are outside this interval.
