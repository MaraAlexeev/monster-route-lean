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

then gives the formula after summation. At odd prime order $p$, $w=1+1/p$, so the new weight is exactly $1-1/(2p)$. This gives $5/6$ for order three. The same energy argument applies whenever $a=n+1$. Oddness by itself does not establish that equality.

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

The theorem assumes a good mixed move. Its existence remains to be proved. Identifying the common invariant algebra also leaves the complementary module to compare. A [separate argument](VOAProof/MixedExchange.lean) constructs both crossing maps if the required charged comparison is available.
