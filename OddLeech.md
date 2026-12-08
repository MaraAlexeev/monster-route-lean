# A common fixed algebra for odd Leech turns

**Recognition is incomplete.** The new construction supplies a cyclic fixed algebra in the actual successor and Moonshine. It does not identify their moving sectors. In particular, it does not prove `FrameIdentifications`, even for order three.

## What is proved without a comparison hypothesis

Suppose an actual Leech edge with generator $g$ of odd order $n>1$ has current-free good destination $Y$. There is a lift $h$ of lattice inversion commuting with $g$. Put $t=gh$ and $D=V_\Lambda^{\langle t\rangle}$. Then $t$ has order $2n$, and both $Y$ and the concrete Moonshine model contain $D$ **as the full fixed algebra of an automorphism of exact order $2n$**. The copies come from restricting the given Leech edge and an inversion edge. See [OddCommon](VOAProof/OddCommon.lean) and [CoprimeLift](VOAProof/CoprimeLift.lean).

The smaller algebra $D$ replaces the old stationary algebra $V_\Lambda^{\langle g\rangle}$ for this comparison. We have not embedded that larger algebra in Moonshine. The constructions work for odd composites as well.

### Why both copies exist

1. [CyclicGraph](VOAProof/CyclicGraph.lean), [PairedRigidity](VOAProof/PairedRigidity.lean), [CyclicRigidity](VOAProof/CyclicRigidity.lean) and [OneIntertwiner](VOAProof/OneIntertwiner.lean) now retain the fixed map and intertwine the gradings. The original theorem signatures remain available.
2. [CentralizerLift](VOAProof/CentralizerLift.lean) pulls the actual generator twist back by a commuting automorphism. Twisted uniqueness gives an intertwiner preserving integral weights. Project to the generator sector, apply that intertwiner, and invert the projection on the sector. The strengthened comparison extends the prescribed base action through the multiplication of the actual destination.
3. [CyclicKernel](VOAProof/CyclicKernel.lean) controls the ambiguity. A commuting automorphism fixing the base pointwise acts by a scalar on any occupied phase. Find one eigenvector in a finite weight space and propagate it by single modes. Going around the cycle gives an $n$th root of unity. When a primitive phase occurs, the automorphism is a power of the grading symmetry.
4. If the source automorphism has order $m$ coprime to $n$, the lift's $m$th power fixes the base, hence its $mn$th power is trivial. Take the lift to a power divisible by $n$ and congruent to one modulo $m$. Its order divides $m$. Applying the kernel result on the source proves equality. The product with the dual grading now has exact order $mn$ and fixes precisely the original common algebra. This part applies to any good cyclic edge.
5. [LeechLifts](VOAProof/LeechLifts.lean) retains the trivial lattice action of the diagonal conjugator. [CommutingInversion](VOAProof/CommutingInversion.lean) applies this to the conjugate of $g$ by standard inversion. Composing the conjugator with inversion gives $h$. Conjugating the concrete inversion move supplies an edge for $h$. Apply step 4 to each edge using the other generator.

### Energy of the product turn

[MixedEnergy](VOAProof/MixedEnergy.lean) proves that any lowest model of the mixed twist has weight $(3-w)/2$, where $w=a/n$ is the original balanced energy. This does not assert existence of a mixed twist. Doubling permutes the angle multiset by integrality of the traces and oddness of the order. For $f(x)=x(1-x)$ on fractional parts, the identity

$$f(x+1/2)=1/4+f(2x)/2-f(x)$$

then gives the formula after summation. For every odd order in this problem, the mixed weight is **exactly** $1-1/(2n)$. At order three this gives $5/6$. The key is to show that the integer $a$ exceeds $n$ by just one.

There is also a state of weight one in every such mixed lowest model. [MixedLevel](VOAProof/MixedLevel.lean) finds the smallest positive angle in the product turn and uses a raising mode. This needs no mixed edge. Existence of the model is still a hypothesis.

### Why the excess is one

A rotation on 24 currents has 24 eigenvalues. Integrality collects them into whole blocks of primitive roots of unity. A block of order $d$ uses $\varphi(d)$ dimensions. There are 137 ways to spend 24 dimensions using odd blocks of order greater than one. The [full period theorem](VOAProof/FullPeriod.lean) requires a block of order $n$ itself. This leaves 28.

Write the eigenvalues as $\exp(2\pi i r/n)$ with $0\le r<n$. The energy test

$$4na=\sum_r r(n-r),\qquad a\in\mathbb Z,\quad a>n$$

leaves thirteen possibilities, counting angles with multiplicity. Four of them would give $a-n>1$. Here the geometry of the shortest Leech vectors decides the question.

Take one shortest vector $v$ on each line and put $x=\langle v,gv\rangle$. Unless the line returns to itself, $x$ is one of $0,\pm1,\pm2$. Thus

$$\frac{x(x^2-1)(x^2-4)}{720}$$

vanishes except on returning lines, where it gives $+1$ or $-1$ according to the sign of the return. The [shell moments](VOAProof/SignedLines.lean) compute the sum from the spectrum alone. An odd turn cannot reverse a line. It fixes no vector on a shortest line because the destination has no currents. Its square generates the same group. Both sums must vanish. Yet the four exceptional spectra predict respectively 125, 49, 6 and 8 for **each** sum. Lean uses just the vanishing of their sum to exclude all four.

Here is the resulting list. An exponent denotes multiplicity of a whole block.

| Order | Blocks |
|---|---|
| 3 | $3^{12}$ |
| 5 | $5^6$ |
| 7 | $7^4$ |
| 9 | $3^3\,9^3$ |
| 13 | $13^2$ |
| 15 | $3^4\,15^2$ |
| 21 | $7^2\,21$ |
| 25 | $5\,25$ |
| 33 | $3^2\,33$ |

Every row gives $a=n+1$. These are necessary conditions. Existence and conjugacy do not follow from this table. In [OddOrders](VOAProof/OddOrders.lean), `classify` proves the restriction, `odd_ready` combines the common algebra with the mixed weight formula, and `odd_at_two` removes the separate energy hypothesis from the conditional comparison. The [short arithmetic check](Energy/odd_orders.py) reproduces the counts. Lean verifies the enumeration independently in its kernel.

## What remains

The intended comparison uses the two-circle reflection on $D$. In standard type-zero labels $(i,j)$ for $t$, a candidate primitive label for the $g$ orbifold is $(2,n)$ and its reflected partner for inversion is $(n,2)$. Both have order $2n$ for odd $n$. In the two-circle construction these labels give opposite first charges and equal second charges. The mixed ground at $(1,-1)$ would give the reflecting current. These label identifications rely on orbifold theory and have not been proved here. An identity map on $D$ need not identify the moving sectors.

[MixedReflection](VOAProof/MixedReflection.lean) generalizes the use of the existing reflection. Given separate copies at opposite charges, it constructs the change of neutral coordinates and compares the two extensions. In particular, the charges need not be $\pm1$, and the two primitive grading eigenvalues may differ.

[MixedRoute](VOAProof/MixedRoute.lean) connects the result to the existing weight-two test. The outstanding `MixedInput` asks for a lowest mixed twist, an auxiliary VOA with the indicated axes and neutral algebra, the stress decomposition, a nonzero charged state of the mixed ground energy, and the two separate phase placements. The first placement need only be nonzero and land in its highest space. The second must be faithful and cover the opposite highest space. The ambient algebra and these placements remain genuine mathematical inputs. The weight calculation does not produce them.

### Literature

[Abe, Lam and Yamada, Lemma 3.2 and Theorems 4.2–4.4](https://arxiv.org/pdf/1705.09022) study the order-$2p$ construction and prove the classical odd-prime Moonshine identification. The common-base proof here instead lifts centralizing symmetries using the project's checked uniqueness and rigidity results. The suggested residue labels follow the type-zero conventions of [van Ekeren, Möller and Scheithauer, §§4–5](https://arxiv.org/pdf/1507.08142). For the broader classical correspondence see [Carnahan, Theorem 4.5](https://arxiv.org/pdf/1707.02954). These papers supply context. Their results have not been added as Lean axioms.

## Additional checks on the moving parts

[CyclicSupport](VOAProof/CyclicSupport.lean) proves `primitive_live` for any exact finite cyclic symmetry on a simple VOA. Occupied exponents are closed under taking nonnegative differences by single-mode spanning. Their smallest positive member divides both the period and every occupied exponent. Exact order forces that member to be one.

The same file proves `joint_live`. For commuting symmetries of coprime exact orders, any prescribed pair of primitive eigenvalues occurs simultaneously. In particular, on the odd-order successor the primitive dual phase with negative inversion sign exists. On Moonshine there is a vector negative for the dual involution and primitive for the lifted odd turn. These conclusions do not assert a particular weight. The theorem `coprime_lift_unique` also shows that for a specified grading and a specified action on its fixed algebra the lift commuting with that grading and satisfying the coprime period is unique.

The [verification record](VOAProof/leech-comparison-verification.txt) includes the joint import check and the hypotheses of the comparison theorem.

## Comparing individual phases

[StripTransport](VOAProof/StripTransport.lean) shows how comparisons of phases multiply and preserve their orders. [StripSeed](VOAProof/StripSeed.lean) and [StripProduct](VOAProof/StripProduct.lean) turn a nonzero intertwiner with prescribed output phase into an invertible comparison. [TwistDenominator](VOAProof/TwistDenominator.lean) reduces the denominator of a twist when its order drops, preserving twisted Jacobi and simplicity. Constructing the initial intertwiner is still necessary.

[Crossing](VOAProof/CoprimeCrossing.lean) gives a second way to finish the comparison. On the original Leech algebra, find two maps into the integral parts of the generator twists. They must intertwine the common algebra through mutually inverse identifications, and each must be nonzero on a specified ordinary phase. No output phase needs to be guessed. The theorem transfers the maps to the successors and identifies all their products. The two input maps remain to be constructed.

## What a mixed move would force

There is a useful conclusion even before constructing the missing maps. Suppose a good cyclic move exists for the product $t=gh$ of the odd turn and the commuting inversion. Write $Z$ for its destination and $z$ for the dual symmetry. Then [MixedHalf](VOAProof/MixedHalf.lean) proves all three assertions below.

1. $Z$ is isomorphic to the Leech theory.
2. The involution $z^n$ negates every current of $Z$.
3. Its full fixed algebra occurs as the full fixed algebra of an involution on the original quiet successor $Y$.

The proof first detects currents by [comparing the two energies](VOAProof/MixedCurrents.lean). A [partial extension](VOAProof/PartialExtension.lean) then carries an entire subgroup of phases across the comparison. This identifies the invariant algebra for the half-period. At order three the mixed turn has order six, and its half-period means the third power of the dual symmetry.

### Two ways to identify the complementary module

[MixedAdmissible](VOAProof/MixedAdmissible.lean) checks the hypotheses on the turn itself, including positivity for nonidentity powers and the type-zero condition. Two routes now remain available.

* **Use one sector of the reverse construction.** Suppose the mixed move exists. For the reverse move it suffices to identify the middle sector, with the same identification on the common fixed algebra. [ReverseHalf](VOAProof/ReverseHalf.lean) extracts the inversion comparison. [OddOrbifold](VOAProof/OddOrbifold.lean) proves that this restricted cyclic construction at order $2n$ suffices for every realized odd turn of order $n$. At order three only the construction at six is needed.
* **Work inside the fixed algebra of Leech inversion.** A forward mixed move supplies this algebra as the full fixed space of an involution on the quiet destination. Its complement starts in weight two. [PlusTest](VOAProof/PlusTest.lean) gives a finite test on the lowest spaces, and [PlusRoute](VOAProof/PlusRoute.lean) proves recognition given the test and the forward construction.

Neither the required general cyclic construction nor the static test has been proved here. A [separate argument](VOAProof/MixedExchange.lean) constructs both crossing maps if the charged comparison is available.

### Prime orders

[PrimeFrameMove](VOAProof/PrimeFrameMove.lean) proves that at odd prime order the frame condition forces the absence of fixed currents and gives admissibility. Every good move for such a turn is current-free. Given cyclic construction at $p$ and $2p$, the theorem supplies the actual first-sector witness requested in the frame identification problem. This last assertion needs the two constructions. At order three they are the constructions at three and six.

### How little of the reverse construction is needed

Suppose the mixed move has been constructed. Its dual involution is the half-period power. To recover the middle sector one can start with fields for a single column on which modes have integral or half-integral indices according to parity. The precise assumptions are in [HasColumn](VOAProof/HalfColumn.lean). The column must see the ordinary minus phase of the mixed turn and respect the common fixed action. The fields may satisfy the identities up to the specified scalar factors.

[HalfFields](VOAProof/HalfFields.lean) absorbs the factors into the actions. [HalfGrading](VOAProof/HalfGrading.lean) then gives a twisted module. Pass to a [cyclic submodule](VOAProof/HalfCyclic.lean) and a [simple quotient](VOAProof/HalfQuotient.lean) retaining the required vector. [HalfSeed](VOAProof/HalfSeed.lean) identifies the part needed for the comparison. Thus one can prove recognition without constructing the entire reverse move. The forward move and the fields on this column are still needed.

[ColumnFactor](VOAProof/ColumnFactor.lean) relates the scalar corrections for the acting algebra and its column. [LineTurn](VOAProof/LineTurn.lean) constructs the dual symmetry on a normalized cyclic line. A nonzero first block guarantees its exact order. These results handle normalization once the indicated graded fields have been supplied.

### A construction target at order six

[RawOdd](VOAProof/RawOdd.lean) gives an alternative to assuming a forward cyclic move. For an order-three turn, work with the order-six product. Construct the ordinary cyclic line of sectors and one column on which it acts with integral and half-integral modes. Scalar corrections are allowed. [LineAndColumn](VOAProof/MixedConstruction.lean) specifies the fields, the neutral embedding, the twist models, and the maps connecting the required pieces. [MixedLevel](VOAProof/MixedLevel.lean) supplies a current in any such mixed lowest model.

There is now **one remaining span condition** in this construction. The raw Zhu relation space must contain every positive degree. [MixedZhuOnly](VOAProof/MixedZhuOnly.lean) proves the result for every odd order in `odd_from_zhu` and specializes it to order three in `three_from_zhu`.

Why can we drop the separate $C_2$ test? The Zhu condition gives simplicity. For the resulting simple line, the common fixed copy allows finiteness to [descend](VOAProof/InvolutionDescent.lean) through one involution and [ascend](VOAProof/InvolutionAscent.lean) through the other. [SparseCofinite](VOAProof/SparseCofinite.lean) applies the argument to these particular spaces. Given simplicity independently, `finite_window` also bounds the degrees one must check for the Zhu test. The proof still needs the fields and the connecting maps.

The test can be restricted further. [MixedNeutral](VOAProof/MixedNeutral.lean) asks only about positive weights in the original fixed algebra. Express their images as linear combinations of Zhu circle products whose two inputs have opposite charges. [ReturnCircles](VOAProof/ReturnCircles.lean) explains the choice of charges by projecting the relations to charge zero. Once the conformal vector belongs to that span, [MixedWindow](VOAProof/MixedWindow.lean) proves that a finite range of positive weights suffices. The bound is existential. Establishing the span for constructed fields remains a separate problem.

[HalfForecast](VOAProof/HalfForecast.lean) explains how a column action can be determined by its returns. If the terminal readings separate vectors, truncation and the Jacobi recursion force the intermediate coefficients. [ProbeCriterion](VOAProof/ProbeCriterion.lean) characterizes realization of a marked table on the half-integral weight grid in terms of consistent responses to these tests. In particular [HalfWeak](VOAProof/HalfWeak.lean) recovers the full Jacobi identity from the ordered association law under its truncation, support and derivative hypotheses. Establishing those composition relations for the proposed coefficients remains open.

### Finiteness under a cyclic symmetry

[CyclicDescent](VOAProof/CyclicDescent.lean) proves that the algebra fixed by any finite cyclic symmetry of a simple, C₂-cofinite theory is itself C₂-cofinite. At prime order, the proof controls products of opposite phases in high degrees. For composite order, take fixed points first under a subgroup of prime order and then under the induced symmetry. This supplies finiteness even when the cyclic order has repeated factors.

For the order-six comparison, [OpenSquare](VOAProof/OpenSquare.lean) separates the operator identity into four tests. [SquareWindow](VOAProof/SquareWindow.lean) proves that on any given finite-dimensional linear family of candidates, some finite range of grades suffices for the square identity. The bound comes from stabilization of kernels. We still need suitable candidates and a proof of the tests.

## Reading just the middle column

[MiddleColumn](VOAProof/MiddleColumn.lean) gives a direct use of the general return construction here. Suppose the forward move of order $2n$ for the product of the odd turn and inversion has been realized. Its projections determine a rectangular array with $2n$ columns, including explicit candidates for multiplication in each column.

Only column $n$ is needed for this comparison. If its fields satisfy twisted Jacobi, Lean constructs the reverse middle sector with the required identification of the common algebra. The earlier recognition theorem then identifies the quiet successor with Moonshine. The forward mixed move and the multiplication identity in this one column remain to be established.

[OrderedMiddle](VOAProof/OrderedMiddle.lean) reduces this last identity to the ordered comparison described in [One order of multiplication](ChargedSectors.md#one-order-of-multiplication).

There is a further simplification. [MovingMiddle](VOAProof/MovingMiddle.lean) needs only the ordinary outputs of pairs of moving states in this test. The [three-insertion argument](ChargedSectors.md#why-the-ordinary-output-suffices) explains why these outputs suffice.

## A tensor construction of the missing products

In a column, the data we know best are the products that return to the original row. Suppose the rows have been realized in a braided tensor category of ordinary modules, with invertible objects and the specified axis. An isomorphism back to the original row can then be cancelled against its inverse. This constructs the missing products. The scalars on the original returns matter, since they determine the normalization of all the other arrows.

* [FullReturns](VOAProof/FullReturns.lean) shows how fullness and simplicity lift ordinary nonzero returns under its hypotheses.
* [OrdinaryPaths](VOAProof/OrdinaryPaths.lean) derives the twisted Jacobi identity from ordinary product and iterate comparisons. It uses convergence and analytic continuation over a $C_2$-cofinite base.
* [PrescribedModule](VOAProof/PrescribedModule.lean) builds the twisted action with the prescribed returns. [ColumnTensor](VOAProof/ColumnTensor.lean) connects this construction to the moving-pair test when the weights, phases and ordinary readings are identified with the actual cells.
* [TensorRoute](VOAProof/TensorRoute.lean) gives a related sufficient criterion for odd Leech recognition using two placed axes. Its hypotheses include the tensor realization, the placements, a low weight, bounded comparison tests and the neutral Zhu condition.

The actual tensor realization and the identifications with the old rows still require proof. These results provide a second way to approach the same missing multiplication laws.

## Which middle-column products remain

For the approach using a forward mixed move, [distinct_middle](VOAProof/DistinctRoute.lean) needs only ordered comparisons in the middle column that start in a nonzero row, pass through a different nonzero row and end in row zero. [The repeated-row proof](ChargedSectors.md#why-every-order-two-move-has-a-reverse) covers every other itinerary. Here the mixed move has order $2n$, so these tests can remain even though the middle power itself is an involution.

## Using only the two ordinary algebras

[TensorMiddle](VOAProof/TensorMiddle.lean) gives another way to do the middle-column comparison once the forward mixed move exists. It asks for a braided abelian tensor category realizing the ordinary modules and their intertwiners over the common fixed algebra, with the fullness and simplicity conditions in the theorem. One must represent the two original algebras there with their specified phases and base inclusions.

[ColumnAxes](VOAProof/ColumnAxes.lean) then identifies the other cells and deduces the moving comparisons. No separate choice of an interior product appears in the hypotheses. Constructing this tensor correspondence and the two presentations remains open.

There is also progress on the route through the plus algebra. [OrdinaryRegular](VOAProof/OrdinaryRegular.lean) gives a test on simple lowest spaces for regularity in the strongly finite setting. [PlusInduction](VOAProof/PlusInduction.lean) gives a recognition argument from induction of an invertible ordinary model, conditional on the tensor data there. These are separate ways to approach the remaining identifications.

## Using transversality

There is a way to eliminate the separate regularity test on the mixed construction. In the ordinary comparison, require the original Leech axis and the proposed joined axis to have only the neutral label in common. [Exhaustion](VOAProof/Exhaustion.lean) uses holomorphicity of Leech to control the resulting ordinary orbits. [TransverseRoute](VOAProof/TransverseRoute.lean) deduces recognition for odd turns.

This argument still needs the ordinary tensor comparison and the axes with their unit and intersection properties, the indicated embeddings and even reading, a weight-one vector and one of the two comparison hypotheses on the plus algebra. The exact inputs are in `TransverseModels` and `odd_from_transverse`.

[MarkedAxis](VOAProof/MarkedAxis.lean) connects the ordinary comparison to an actual simple twist. The double braiding selects a power of the symmetry. Inducing around the orbit and taking a simple quotient might appear to lose the summand we wanted to follow. [OrbitGeneration](VOAProof/OrbitGeneration.lean) proves that any nonzero vector of any one summand generates the whole orbit. Consequently every summand embeds in that quotient. When the pairing is primitive and the inducing model has integral lowest weight, [AxisWeights](VOAProof/AxisWeights.lean) places all integral weights of the twist in that model. The construction uses the stated ordinary comparison and labelled axis data.

[OrdinaryPlacement](VOAProof/OrdinaryPlacement.lean) and [OrdinaryReading](VOAProof/OrdinaryReading.lean) now construct the placements from integral ordinary modules with the stated positivity and vacuum properties and an even sample map. [KnownPower](VOAProof/KnownPower.lean) compares the double braiding to a power already read in a twist, given separation. This still requires a realization of the ordinary models.

## Two ordinary comparisons

[OrdinaryRoute](VOAProof/OrdinaryRoute.lean) combines these steps for every odd order. The inputs are separation of the power twists, an ordinary comparison for Leech plus, and one for the fixed algebra of the commuting product, as specified in [LeechInput](VOAProof/LeechInput.lean). [JoinReads](VOAProof/JoinReads.lean) calibrates the two labels using existing destinations. [JoinedPlacement](VOAProof/JoinedPlacement.lean) constructs the mixed placements and accounts for their weights. This route leaves the construction of the ordinary tensor comparisons open.

[OrdinaryRecognition](VOAProof/OrdinaryRecognition.lean) discharges separation using the branch theorem. Thus only the two ordinary comparisons are needed on this approach, including at order three.

## Recovering the labels from multiplication

An ordinary comparison can start with each whole extension. [UngradedInput](VOAProof/UngradedInput.lean) asks for a tensor description of ordinary modules over the fixed algebra, including a multiplication with the given unit whose coefficients recover the ordinary extension product. The symmetry splits the extension into its eigenspaces. [OrdinaryAxis](VOAProof/OrdinaryAxis.lean) recovers the labelled products by restricting that multiplication. Simplicity and the exact order guarantee that every phase occurs.

[UngradedRecognition](VOAProof/UngradedRecognition.lean) applies this argument twice, over Leech plus and over the indicated fixed algebra of the commuting product. It gives odd recognition conditional on the two ordinary comparisons, including their extension law. Constructing those comparisons remains open.

## One tensor theorem would cover every odd order

[OrdinaryTensor](VOAProof/OrdinaryTensor.lean) now derives the extension law from a correspondence between ordinary intertwining operators and morphisms in a braided tensor category. In particular, the correspondence has to identify the analytic comparison of two orders of multiplication with categorical associativity. [AmbientAssociation](VOAProof/AmbientAssociation.lean) proves the needed series relation for the multiplication of an existing extension.

[TensorRecognition](VOAProof/TensorRecognition.lean) checks the implication for all odd orders. A theorem giving this correspondence for every strongly finite vertex operator algebra would suffice. The more precise version needs it only over Leech plus and the indicated fixed algebras of commuting products. Lean proves the strong finiteness needed here. The correspondence itself is still a hypothesis. Recognition identifies a destination when the move exists.
