# Which products do we have?

Imagine a square with $n$ rows and $n$ columns. Each small square stands for a space of states. A multiplication rule must say what happens when we pick a state in one square and another state anywhere on the board. The row numbers add, and so do the column numbers, both modulo $n$. Knowing the address of the answer still leaves its value to be found.

We can fill in two large parts of this table. A state from the top row can act anywhere. Two states from the left column can also be multiplied. The difficulty is to make all the other products agree with these.

## The two known multiplications

Write $V$ for the original theory, $W$ for its successor, and $U=V^g$ for the algebra they share. The top row consists of the ordinary eigenspaces of $g$ on $V$. The remaining rows are the [power twists](Branches.md#when-two-positions-on-the-clock-coincide). In row $i$, column $j$ denotes the phase $\exp(-2\pi\mathrm i j/n)$.

[ChargedSectors](VOAProof/ChargedSectors.lean) proves the following statements.

* **Across a row.** Choose any nonzero vector in column $j$. Act on it by all modes of all ordinary states of phase $a$. These outputs span precisely the column whose phase is $a$ times the original phase. This is the theorem `across`.
* **Down the first column.** The projection in the definition of a move induces an actual linear equivalence from each corresponding eigenspace of $W$ to its selected piece. Averaging over the dual symmetry proves surjectivity even for a nonprimitive eigenvalue. Transport the modes of $W$ along these equivalences. The resulting bilinear maps `down` span the output piece from every nonzero right input. This includes products that wrap around the square, using the fixed algebra at the origin.
* **Recognizing the pieces.** Fix a row and its lift. If two nonzero matrix coefficients agree on every mode of every fixed state, the input vectors in that row must have the same phase, provided each has a definite phase and the coefficient on the input is nonzero. [Branch detection](Branches.md) distinguishes different twists. The ordinary case also works when the twisting power has smaller order than $g$.

## The two states needed for reflection

Add two charge coordinates $p,q$ and put $m=4n-1$. A state of original weight $w$ has proposed energy before oscillator excitations

$$w+\frac{p^2}{4n}+\frac{q^2}{4nm}.$$

For every nonzero homogeneous vector of a power twist at an allowed charge this is an integer. The proof combines the weight formula for the actual twist with the quadratic calculation on the [gluing subgroup](VOAProof/IsotropicLabels.lean).

Suppose a realized Moonshine turn is Fricke. Changing the generator of its cyclic group preserves the destination, hence preserves the Fricke property by the return criterion. The generator and its inverse both have bottom weight $1-1/n$. The rotation equation puts their ground states in the required columns.

| Twist | Column | Charges | Proposed energy |
|---|---|---|---|
| $1$ | $-1$ | $(2,0)$ | $1$ |
| $-1$ | $1$ | $(-2,0)$ | $1$ |

The theorem `opposite_grounds` supplies both nonzero ground vectors. To obtain reflection by a pair of currents, the second-order pole of their product must be nonzero for a suitable choice of vectors. We can now [construct the inverse-row product and normalize that pole](#the-actual-product-of-inverse-rows). Its compatibility with a common charged multiplication and the required embeddings remains open.

## How a path back to the vacuum proves a pairing

There is a way to avoid computing that particular product directly. [AxisLocality](VOAProof/AxisLocality.lean) proves the following conditional argument. It starts with projective charged fields, meaning that exchanging fields can introduce scalar factors. Constructing those fields is still open in this project.

### Three checks determine all diagonal exchange factors

Use the two generating labels $(1,0)$ and $(0,1)$ of the sector square, with their corresponding circle charges. Check ordinary exchange on the vacuum for one productive pair on each axis. Check that one product between the axes is nonzero.

Why does this suffice? Exchange twice on the vacuum. Multiplying by a power of the difference of the two formal variables clears the locality relation. It cannot erase a nonzero product in this calculation. At the constant term of the inner vacuum series, only the creation term survives. The two exchange factors must therefore multiply to one.

On each axis this argument compares projective exchange with ordinary exchange and gives diagonal factor one. Between the axes it gives reciprocal factors. The pentagon and hexagon equations now give diagonal factor one on the sum of the generators as well. The [rank-two normalization theorem](Gluing.md) propagates these three checks to every label and corrects the fields to give ordinary locality.

### A detour through the two known products

Let $e$ be the proposed reflecting current. Suppose repeated homogeneous modes, with linear combinations allowed, can take $e$ back to the vacuum. Suppose also that $L_1$ kills the weight-one space and that this space is spanned by simultaneous charge and sector vectors.

The corrected algebra then has a normalized invariant form. Its radical is stable under all modes. Correcting a homogeneous product only multiplies it by a nonzero scalar, so the path to the vacuum survives. If $e$ belonged to the radical, the vacuum would too, contradicting normalization. Orthogonality of different weights gives a partner of weight one. Conservation of both charges forces a partner with the opposite charges. The evaluation formula for the invariant form on currents gives the nonzero second pole.

One can try to take the path entirely along the known products. Move across the first twisted row into column zero. Then use the destination algebra to reach the vacuum. The extra oscillators complicate this argument. The theorem `return_by_axes` handles them whenever each charged coefficient is a nonzero multiple of the required bare coefficient plus contributions from strictly higher mode indices, acted on by operators preserving the relevant subspaces. At sufficiently high indices the bare coefficients vanish. Descending induction therefore recovers them all.

The resulting route, `full_of_path_products`, asks for the projective fields, the three tests, the placements of the required pieces and the path and grading conditions above. It also retains the Leech identifications and the group comparison. The path argument removes the need to supply the opposite current and its pairing separately.

## Two leading terms suffice

[LeadingReturn](VOAProof/LeadingReturn.lean) proves a stronger fact about the two known products. For **every realized Fricke move**, two single modes take the chosen lowest vector to the vacuum. At each step we can use the first nonzero coefficient of the series. This matters because the charge construction adds a series starting with the identity.

1. Start with a nonzero lowest vector $x$ in the generator twist. Acting by ordinary states of inverse phase spans column zero. Choose a homogeneous state $u$ with a nonzero action there. Truncation gives a largest numerator $k$ with $u_{k/n}x$ nonzero. This vector comes from a homogeneous state $w$ of the destination.
2. By simplicity, acting on $w$ by destination states of inverse phase spans the fixed space. Project to weight zero. Some homogeneous $v$ has a mode with nonzero vacuum coefficient. Since both inputs are homogeneous, the whole output is a multiple of the vacuum. Rescale $v$ to make it the vacuum. Every higher mode vanishes by positivity.

The theorem `fricke_return` proves this without any extra assumption about multiplication. Now let $d,m,t$ be the weights of $u,w,v$. The charged indices are $d-m$ and $t+m+1$. Indeed $k=n(d-m)-1$, and the two charge inner products are $-1/n$ and $-2$. The positive-degree oscillator terms would use strictly higher bare mode indices. Every such term vanishes.

The theorem `dressed_journey` checks the two resulting coefficients, allowing arbitrary creation operators in the exponential recursion. Finally `charged_return` proves the path condition of the invariant-form argument whenever the ambient fields restrict to these charged actions up to nonzero scalars. It needs no separate assumption on oscillator stability. Constructing compatible fields on the entire space remains open.

## Reading a product in a third direction

Suppose we can multiply $u$ by $x$ and pair the result with $y$. If the pairing is nondegenerate, this same number can tell us what to put opposite $u$. We can do this one weight at a time, even when the whole algebra is infinite dimensional.

Write $V$ and $W$ for the source and destination. Fix a nonidentity row $i$. The projection of the move restricts to an isomorphism $P$ from the corresponding phase of $W$ onto column zero of that row. Let $x$ be in column $j$ and let $y$ be in the opposite row phase of $W$. Use the normalized invariant forms of both endpoints.

For an ordinary state $u$ of weight $d$ and column $-j$, the coefficient $u_{k/n}x$ lies in column zero. Define $C_{k,d}(y,x)$ in ordinary column $j$, weight $d$, by the equation

$$
\langle C_{k,d}(y,x),u\rangle_V =
\langle y,P^{-1}(u_{k/n}x)\rangle_W .
$$

[ThreePoint](VOAProof/ThreePoint.lean) proves the following facts about **each actual row**, including those indexed by nonprimitive powers.

* The tensors exist and are bilinear. Once the forms, lift and projection are fixed, the displayed equation determines them uniquely. The proof represents a functional on the finite weight space, then averages onto the required phase. The arbitrary extension of the inverse away from column zero drops out.
* For every pair of nonzero inputs, some coefficient is nonzero. Indeed $y$ detects some vector of the opposite phase by nondegeneracy. The modes on $x$ span the entire column containing its image under $P$.
* If $x,y$ have weights $h,m$, a nonzero output requires $h+d-k/n-1=m$.
* Translation at $u$ gives an exact recurrence. Move $L_1$ across the form and differentiate the twisted field using $L_{-1}u$. This gives

$$
L_1 C_{k,d}=-\frac{k}{n} C_{k-n,d-1}.
$$

For $h=1-1/n$, the only possible numerator is $k=(d-m)n-1$. It never vanishes. Read the recurrence upwards. Once a coefficient is nonzero, every subsequent degree has a nonzero coefficient. Positivity bounds the degrees below, so the first nonzero coefficient is killed by $L_1$. This is the content of `fricke_series`.

The tensors here are matrix elements with a specified ordering of the insertions. To use them as fields with the inputs at other positions one must account for the change of local coordinates. We still need compatibility when composing operations with several moving insertions.

### What happens when another fixed state enters

[MixedJacobi](VOAProof/MixedJacobi.lean) verifies an identity with a further insertion $a$ of the common fixed algebra. Test a three-point coefficient against a product $a_l u$. The Jacobi identity expresses this in terms of two possible orders of action. In one term $a$ acts in $W$ after the projection has been inverted. In the other it acts on $x$ before taking the three-point coefficient. The precise binomial factors and shifts are in `paired_jacobi`, which allows all three integer mode parameters.

The proof chooses a common truncation bound, applies twisted Jacobi in the original row and transports the fixed action through $P$. The inverse used here exists by `column_inverse`. The formula only evaluates it on column zero. This proves compatibility with a fixed insertion.

### Both ordinary insertions can move

There is a stronger identity in the same file. Fix a twist row and take a state $x$ of phase $a$ there. Insert two ordinary states $u,v$ of phases $c,f$ with $cfa=1$. Acting first by $v$ puts the intermediate vector in phase $fa$. Acting first by $u$ puts it in phase $ca$. Thus the two orders probe different three-point tensors. The product of $u$ and $v$ probes the original phase $a$.

The theorem `moving_jacobi` proves the exact binomial identity relating all three readings. It allows every supported fractional numerator, including those outside the integral modes. Phase conservation puts each final vector in column zero, so one can invert the actual sector projection and pair with $y$. Applying this linear functional to twisted Jacobi gives the result. The theorem `numerator_cut` verifies the existence of the common finite cutoff.

This handles two moving **ordinary** insertions on the same twist row. The missing compositions involve actions between different twist rows. For example, in the [Leech comparison](OddLeech.md#how-little-of-the-reverse-construction-is-needed), the negative phase would receive outputs from the middle column. One must transform the insertion coordinates before using these tensors there. For inputs of weights $m,h$ and output weight $d$, the half-integral mode would have numerator $2(m+h-d-1)$. The horizontal test numerator $k$ in the defining equation has a different meaning.

## Changing the order of the insertions

The [order calculation](VOAProof/OrderChange.lean) addresses the mismatch of indices. Fix homogeneous inputs of weights $h$ in the twist row and $m$ on the destination side. For ordinary output weight $d$, the degree rule singles out the horizontal numerator

$$k_d=n(h-m-1)+nd.$$

The constant term $n(h-m-1)$ is an integer because at least one reading is nonzero. Write $f_d=C_{k_d,d}(y,x)$. Its lowering rule is

$$L_1 f_d=(m-h-d+1)f_{d-1}.$$

The sign of the degree term matters. In the opposite order, the rule expected for two quasi-primary inputs is $L_1 b_d=(m-h+d-1)b_{d-1}$. The output translation gives exactly this change. Define

$$b_d=\sum_{j=0}^{d}\frac{L_{-1}^j}{j!} f_{d-j}.$$

The first nonzero term survives. Every term has the right phase and weight. Commuting $L_1$ through the powers of $L_{-1}$ contributes the correction that reverses the sign of the degree term. Lean proves this for the actual three-point tensors in `reverse_series`.

For a turn of order $2n$, take column $-1$ in multiplicative phase notation, that is, column $n$ in additive notation. In row $i$, $h-i/2$ is integral. Thus the vertical numerators $2(m+h-d-1)$ are integers of parity $i$. They decrease by two as $d$ grows. This gives the required truncation and support for candidate half-integral fields.

## Why the two input sums cannot cancel

A change of the three local coordinates acts at all three insertions. Write $D=L_{-1}$ and $H=L_1$. Keep the output translation above. For the inputs put $y_l=H^l y$ and $x_j=H^j x$. Write $S_{lj}(d)$ for the translated coefficient at output weight $d$ with these new inputs. Its horizontal numerator is $k+(l-j+d)n$, where $k/n=h-m-1$.

Choose the half-turn $\exp(\pi i h)$. The proposed return at weight $d$ is

$$
B_d(y,x)=e^{\pi i h}\sum_{l,j\ge0}
  \frac{(-1)^{l+j}}{l!\,j!}S_{lj}(d).
$$

Both sums stop. The ordinary weights are nonnegative and the twisted weights are bounded below. [DescendantSeries](VOAProof/DescendantSeries.lean) supplies bounds uniform on each pair of weights. [VerticalSeries](VOAProof/VerticalSeries.lean) proves that enlarging the bounds leaves the answer unchanged.

Even though each summand comes from a nonzero series when its inputs survive, one still has to rule out cancellation in the sum. Here there is a simple way to distinguish the terms. Act on an entire sequence by

$$
(\mathcal H S)(d)=H S(d+1)-d S(d).
$$

The earlier recurrence makes $S_{lj}$ an eigenvector whenever it is nonzero. Its eigenvalue is $m-h-l+j$. Let $p$ be the last index with $H^p y\ne0$. The eigenvalue $m-h-p$ occurs **only at $(p,0)$** among the surviving terms. The original pairing theorem and output translation give $S_{p0}\ne0$ for $x\ne0$. A polynomial in $\mathcal H$ can kill every other eigenvalue and leave this one untouched. The entire sum therefore cannot vanish. [ExtremeDiagonal](VOAProof/ExtremeDiagonal.lean) proves this for every nonzero homogeneous pair in the prescribed phases.

## Return modes on an actual row

The weight $d$ term has mode index $r=m+h-d-1$. Denote the corresponding bilinear operation by $Z_r$. [AssembleModes](VOAProof/AssembleModes.lean) combines the separate weights into maps on the two direct sums. Given any positive denominator, one can read off all the modes on that grid. Large enough indices act by zero on any fixed input pair.

[InsertionModes](VOAProof/InsertionModes.lean) moves the two conformal operators through the original pairing. [DescendantTranslation](VOAProof/DescendantTranslation.lean) sums the resulting identities. The sign change of the half-turn as $h$ increases by one is essential. [VerticalModes](VOAProof/VerticalModes.lean) proves the following equations, including the lowest degree.

$$
\begin{aligned}
 Z_r(Dy,x)&=-r Z_{r-1}(y,x),\\
 D Z_r(y,x)&=Z_r(Dy,x)+Z_r(y,Dx),\\
 H Z_r(y,x)&=(2m-r-2)Z_{r+1}(y,x)+Z_r(Hy,x)+Z_r(y,Hx).
\end{aligned}
$$

Together with the weight rule these are the Möbius covariance identities. The output lies in the required ordinary phase. The original denominator always detects every nonzero homogeneous pair. In the negative column of an even-order move the half-integral grid already suffices, with the parity computed above. [SectorReturns](VOAProof/SectorReturns.lean) derives these conclusions from the data of a realized sector.

These operations return to the ordinary row. The choice of a half-turn fixes the signs in the displayed equations. We still need to relate the relative scalars in compositions, to construct the operations with other target rows and to verify their common identities.

## Why the full Jacobi identity holds over the common algebra

There is a second way to compute the same return. It explains both the signs in the formula and the identities it satisfies. Think of three marked positions on a sphere. One holds an ordinary state, one a twisted state, and the third a state against which we read the answer. We can move the positions by interchanging two inputs or by moving one input to the output using the invariant pairing.

Let $U=V^g$, let $X_i$ be the whole twisted row and write $W_i$ for the corresponding eigenspace of the destination. On restriction to $U$, the three spaces $V,X_i,W$ are ordinary modules. The [horizontal action](VOAProof/HorizontalOperator.lean) is an intertwining operator over $U$. This follows by taking a fixed first insertion in twisted Jacobi. Every fractional progression of the other mode is allowed.

Project $X_i$ onto its first column by averaging, then identify that column with $W_i$. The resulting [map to $W$](VOAProof/ColumnHom.lean) commutes with every mode of $U$. Applying it to the horizontal output gives the starting operator in the following calculation. The arrows record the two inputs and the output.

$$
\begin{aligned}
 V,X_i &\longrightarrow W\\
 X_i,V &\longrightarrow W &&\text{interchange}\\
 X_i,W &\longrightarrow V &&\text{adjoint}\\
 W,X_i &\longrightarrow V &&\text{interchange}.
\end{aligned}
$$

The middle step uses the [ordinary adjoint](VOAProof/MiddleReading.lean) of Frenkel, Huang and Lepowsky as formalized in LeanVOA. The invariant forms on $V$ and $W$ identify those two modules with their restricted duals. We never need a self-duality assumption on $X_i$. Each step preserves the intertwining identity for an arbitrary insertion from $U$.

**Why do the two calculations agree?** Test a coefficient in degree $d$ against a vector of degree $d$. Each interchange contributes an exponential of translation. Moving translations across the form turns them into powers of $L_1$. The last interchange therefore stops by degree $d$, regardless of the two inputs. The adjoint contributes the powers of the lowering operator on the twisted input. The first interchange contributes the powers of $L_1$ on the destination input.

There are now just three finite sums. [Reordering them](VOAProof/TestedCoefficient.lean) gives precisely the earlier descendant formula. If the first interchange uses branch $p$, the last must use $-p-1$ in this calculation. Their [phases cancel](VOAProof/CancelTurns.lean) with the alternating signs, leaving the prescribed half-turn. This works for every integer $p$.

[IdentifyReturns](VOAProof/IdentifyReturns.lean) proves equality of the vectors by nondegeneracy on each grade. [AllReturns](VOAProof/AllReturns.lean) extends it by linearity to arbitrary sums of weights. Thus for each realized row **one ordinary intertwining operator over $U$ gives all the explicit returns**, on every column and every positive denominator. Every nonzero coefficient occurs on the original grid and lands in the prescribed ordinary phase.

There is a useful strengthening of nonvanishing. Suppose every coefficient vanished on a particular pair. [Jacobi propagates that vanishing](VOAProof/SilentPairs.lean) to the result of applying any fixed mode to either input. Each nonzero input generates its phase under these modes. One nonzero example therefore rules out vanishing on every other nonzero pair in the same two phases. [GenuineReturns](VOAProof/GenuineReturns.lean) supplies such an example using vectors annihilated by the two lowering operators.

The Jacobi identity just proved has one insertion in $U$. Composing two moving insertions raises a further question, since the intermediate row need no longer be the ordinary one.

## Fixing the scale

A product could satisfy a homogeneous identity and still be off by any nonzero scalar. The first column gives us a way to measure that scalar. Here both inputs come from $W$, so we already know their product.

Write $P_i$ for the projection from $W$ to the selected piece of $X_i$, and $e$ for the common inclusion $U\to W$. For $y\in W_{-i}$ and $w\in W_i$, [AxisProduct](VOAProof/AxisProduct.lean) proves that for every integer $q$ there is a single $v\in U$ with

$$
 Z_i(y)_q P_i w=v,\qquad e(v)=y_q w .
$$

The first rotation on this column is ordinary skew symmetry in $W$. The middle adjoint becomes the invariance formula in $W$, and the final rotation is ordinary skew symmetry again. The two forms agree on $U$ because they give the vacuum the same norm. [CommonForm](VOAProof/CommonForm.lean) proves this directly by writing the first argument as a creation mode applied to the vacuum.

[NormalizedReturns](VOAProof/NormalizedReturns.lean) chooses these operators simultaneously for the rows of any realized cyclic move. Their coefficients [span the entire ordinary phase](VOAProof/ReturnConsequences.lean) on every occupied rectangle. In the negative column, all complex indices that actually occur are half-integral with the required parity, even on sums of different weights.

There are also products going **out** of the ordinary row. Interchange the inputs of the horizontal action and put $P_i w$ into the twisted slot. [BothDirections](VOAProof/BothDirections.lean) gives these operators on the very same rows. They too satisfy Jacobi over $U$, give nonzero series on nonzero pairs, span the target and agree exactly with the old multiplication on the first column.

## Recovering the interior products

Suppose we want the component in row $i$ of a product starting in row $k$, with both rows nonzero. Keep the column fixed. How could we recognize the answer if we saw it?

Choose **one** nonzero homogeneous state $u$ of $W$ in the phase opposite to row $i$. Multiply the proposed answer by $u$ and read every coefficient returning to the ordinary row. These readings distinguish all vectors in the target piece, by the nonvanishing theorem. The [decoder](VOAProof/DecodeReturn.lean) is a linear left inverse to this family of readings.

For an answer of a given weight we need only [finitely many indices](VOAProof/FiniteWindow.lean). Among finite sets of readings choose one whose common kernel has the smallest dimension. Adding one more reading cannot decrease that dimension. So the kernel is invisible to every reading, hence zero. This argument proves existence of a finite choice without giving a practical bound on its size.

We can calculate what each reading would have to be. Suppose the vertical action is a twisted module of $W$ with the prescribed returns. Write $T(u,K)$ for a mode with **numerator** $K$, so its index is $K/n$. Choose $K$ high enough that $T(u,K+an)x=0$ for every nonnegative integer $a$. In its allowed residue, twisted Jacobi gives

$$
\begin{aligned}
 T(u,K+\ell n)T(v,q)x
 &=\sum_{a\ge0}{K/n\choose a}
    T(u_{\ell+a}v,K+q-an)x\\
 &\quad-\sum_{a>0}(-1)^a{\ell\choose a}
    T(u,K+(\ell-a)n)T(v,q+an)x .
\end{aligned}
$$

Project onto the ordinary row. The first sum now uses only multiplication in $W$ and known single returns. In the second sum the inner numerator has strictly increased. Repetition terminates by truncation. [ReadPair](VOAProof/ReadPair.lean) proves the recursion for any positive denominator, extending the earlier [half-column calculation](VOAProof/HalfForecast.lean).

On specified input weights the [cutoffs](VOAProof/BoundedPair.lean) can be chosen in advance from a lower weight bound. Applying the finite decoder gives a [bilinear candidate](VOAProof/InteriorBlock.lean). Assembling over weights yields [truncated fields](VOAProof/InteriorModes.lean). After projecting the acting state to the required charge, the [fractional support rule](VOAProof/ChargedInterior.lean) also holds. These definitions require no prior choice of a vertical module. They use classical choices of finite tests and linear extensions, so they are mathematical constructions in Lean.

**An independent check on the first column.** Here the destination itself gives the vertical action. Place its ordinary modes at multiples of $n$ and put zero everywhere else. [ZeroTwist](VOAProof/ZeroTwist.lean) proves the twisted module laws for this action. [FirstColumn](VOAProof/FirstColumn.lean) proves that the finite calculation recovers every projected product on this column between nonzero rows, for every integer mode, with no scalar ambiguity.

There is a second test on **every** column. Take the acting state from the common algebra $U$. On each row the answer at an integer mode must be the original action of $U$. [InteriorFixed](VOAProof/InteriorFixed.lean) proves this directly, independently of the choice of finite readings.

Here the known return intertwiner has Jacobi with the fixed state on the left. The recursion needs the probe on the left. To [reverse the order](VOAProof/ReverseFixed.lean), use skew symmetry in $W$ on the iterate. Translation turns each derivative into a falling factorial, and the resulting [binomial convolution](VOAProof/CrossBinomial.lean) gives the reversed iterate with its sign. The known fixed action now satisfies the [same finite recursion](VOAProof/NeutralExpand.lean). Each reading agrees, so the decoder returns precisely that action.

## A field on the entire column

The original row fits the same construction. [OriginalRow](VOAProof/OriginalRow.lean) places the adjoint action on the common grid. [AllRows](VOAProof/AllRows.lean) supplies all rows simultaneously from a realized cyclic move between strongly rational theories.

Fix a column $j$ and put its cells together. This is a finite direct sum. For each pair of rows $k,i$, project the acting state onto charge $i-k$ and apply the decoder for row $i$ using the known returns from row $k$. These maps are the entries of a matrix. [ColumnField](VOAProof/ColumnField.lean) multiplies by that matrix to give the action on the whole column.

The charge projection turns out to be redundant. Every leaf in the recursion has multiplied the acting state by a probe of charge $-i$ and then taken charge $-k$. [ChargeForced](VOAProof/ChargeForced.lean) proves that only charge $i-k$ of the original state can contribute.

The field has the right vacuum, truncation, fractional support and conformal operator. Its weights form a lower bounded direct sum with finite dimensional pieces. [ColumnGrading](VOAProof/ColumnGrading.lean) constructs the twisted module given the joint Jacobi identity. [ColumnFixedJacobi](VOAProof/ColumnFixedJacobi.lean) verifies that identity on every column for two fixed insertions at the allowed integer first mode.

There is a useful uniqueness conclusion. Suppose someone constructs a twisted action with this grading and the prescribed single returns. Apply a probe to its output in row $i$. From every other row this probe has zero return. Hence the readings used in the finite calculation are precisely the readings of that row of the actual product. [ColumnUnique](VOAProof/ColumnUnique.lean) proves that the constructed action must equal the matrix above, even if no charge rule was assumed for it.

On column zero we can now verify **all** the joint identities. [ResolveColumn](VOAProof/ResolveColumn.lean) identifies the entire column with $W$ by resolving a state into its cyclic eigenvectors. Under that identification [FirstJacobi](VOAProof/FirstJacobi.lean) proves that every matrix mode is precisely the padded ordinary mode of $W$. This transports Jacobi for arbitrary insertions and proves the full twisted module laws on this column.

## Do the new fields give back the original readings?

Yes, on every column. The key is to identify the ordinary output in coordinates determined by the multiplication itself. Insert the vacuum into the return of row zero. Translation kills the vacuum, so only mode $-1$ survives. Call that coefficient $E$. It commutes with the fixed action. [VacuumPhase](VOAProof/VacuumPhase.lean) proves that on each column $E$ is a bijection onto the corresponding phase in the old theory. Injectivity follows from nonvanishing. The image contains a nonzero vector and all its fixed descendants, so it is the whole phase. The conformal operator shows that the bijection preserves weights in both directions.

Now take a product that ends in row zero. Its probe belongs to the common algebra. We can therefore apply the Jacobi identity of the known return intertwiner, this time in its original order. [ForwardExpand](VOAProof/ForwardExpand.lean) and [ReturnReading](VOAProof/ReturnReading.lean) show that every reading is exactly what we get by lifting the known answer through $E$. The finite decoder recovers this lift.

[ExactReturns](VOAProof/ExactReturns.lean) proves the result simultaneously for arbitrary inputs and modes. The calculation has now passed both boundary tests in every column. It preserves the fixed action and gives back every prescribed single return.

**What is left to show?** For a given column, existence of a compatible twisted action is now equivalent to the joint Jacobi equations for these explicit fields. The equations still need proof outside column zero when moving states occur. In particular a linear decoder can accept an inconsistent collection of readings for a product ending in a moving row. The reflection argument also needs the charged extensions and their specified embeddings.

## Why irreducibility follows

Suppose the joint identity holds. Could the resulting twisted module still split? [SimpleColumn](VOAProof/SimpleColumn.lean) proves that it cannot. Here is why the argument works even when the column index and the order have a common factor.

In a nonzero stable subspace choose a vector occupying as few rows as possible. Restrict attention to vectors in the subspace supported on these same rows. Projection to any occupied row is injective there. Otherwise a nonzero vector in the kernel would use fewer rows.

If two rows survive, one coordinate is therefore a linear function of the other. Acting by fixed states preserves the support and the relation between those two coordinates. But the two rows are twists by different powers. [Branch detection](VOAProof/BranchDetection.lean) distinguishes the powers even from the fixed coefficients at a single vector. This contradiction [isolates one row](VOAProof/IsolateRow.lean).

To reach any other row, choose a nonzero state of the charge difference. It has a nonzero mode on our vector. Indeed, [the states whose every mode kills a given vector](VOAProof/FaithfulVector.lean) form an ideal by twisted Jacobi. For a nonzero vector this ideal omits the vacuum, so simplicity makes it zero. The nonzero result occupies only the requested row. The fixed modes generate its whole cell. Thus the stable subspace contains every cell.

## Reversing a cyclic move

[ReverseColumns](VOAProof/ReverseColumns.lean) proves a conditional converse to a realized cyclic move between strongly rational theories. Given the forward move, Lean constructs the columns and their fields. If the joint Jacobi equations hold on each nontrivial column, there is a reverse move of the same order. One can retain the specified dual generator throughout.

Here are the remaining details of the implication. The [weight calculation](VOAProof/ColumnSpectrum.lean) gives a positive lowest weight on the required grid in every nontrivial column. Weight zero could only come from the original row, and there it belongs to the vacuum phase. The [projection](VOAProof/BackProjection.lean) averages onto the appropriate ordinary phase and lifts it through the vacuum map.

The [dual lift](VOAProof/ColumnRotation.lean) multiplies each row by its charge. The power belonging to the column acts by conformal rotation. Its underlying lift fixes precisely row zero. At a generator, an inverse exponent modulo the order shows that every integral weight is fixed by the lift. This proves both clauses of the [selection rule](VOAProof/SelectColumn.lean), including the one for powers of smaller order.

The direction of the implication matters. A reverse move obtained this way returns to the original theory. Identifying a different, independently given successor is an additional comparison problem.

## Reading the ordinary output

[MixedTerminal](VOAProof/MixedTerminal.lean) proves Jacobi after projection to the ordinary row whenever **either** insertion belongs to the common algebra. This holds in both orders, on every column, with an arbitrary vector as input. It follows from the Jacobi identities of the return operators. The proof keeps the fractional indices when the moving state acts first.

There is a useful way to detect errors in other rows. Read just one weight of the ordinary output. At this weight, sufficiently negative modes of a given outer state give zero on **all** inputs, since all input weights are nonnegative. Yet these observations, taken over all weights after one extra insertion, distinguish every pair of vectors. [FocusColumn](VOAProof/FocusColumn.lean) proves both facts without assuming joint Jacobi.

## One order of multiplication

Given two states $u,v$ and a vector $x$, choose one allowed numerator $K$ for the first state. Compare the ordered product with the iterate at this numerator, for all collision indices and all second numerators. The choice of $K$ can depend on the three vectors.

[NativeWeak](VOAProof/NativeWeak.lean) proves that these comparisons imply all of twisted Jacobi. The proof extends the [half-integral argument](VOAProof/HalfWeak.lean) from the Leech comparison to every positive denominator. It even allows a different output space for the outer action. That is useful when we can compare just one component.

Pascal's rule propagates the equality upwards through the allowed numerators. Taking the vacuum for the second state gives the derivative formula. Skew symmetry in the acting algebra and that derivative formula identify the two iterates, including their signs. Finally the difference between the two sides of Jacobi satisfies a difference equation. It vanishes on the two high sides by the ordered comparisons and truncation. The difference equation carries this vanishing back to every pair of numerators.

[OrderedColumn](VOAProof/OrderedColumn.lean) applies this argument to the candidate actions. [OrderedTerminal](VOAProof/OrderedTerminal.lean) applies it after projection, where the fixed cases are already known. At the ordinary output it suffices to check one order on pairs in which both states move. Extending that conclusion to the other outputs requires a further argument.

## Why the ordinary output suffices

Here is a way to tell whether the proposed multiplication works everywhere by looking only at products that return to the original theory.

**Theorem.** On any column of a realized cyclic move between strongly rational theories, a compatible twisted action exists if and only if the following test succeeds. Take two moving states and any input vector. The first state is in an eigenspace for the column twist. Check the ordered comparison at one allowed outer numerator, for all collision indices and all second numerators, **after projecting the answer onto the ordinary row**. The outer numerator may depend on the states and the vector.

[MovingColumn](VOAProof/MovingColumn.lean) proves the equivalence. The action, if it exists, is the explicit one constructed above. In particular the test uses only the old products, forms and finite linear algebra on weight spaces.

Why can errors in other rows never escape this test? The one-order argument and the two mixed identities give Jacobi at the ordinary output. Fix one weight of this output and call the observation $f$. For every state $w$, the map $fY(w,h)$ vanishes for sufficiently negative numerators $h$, uniformly on the whole input space. The [three-insertion argument](VOAProof/PropagateResidue.lean) proves Jacobi at **each** observation $fY(w,h)$ too. Those observations distinguish all vectors, which proves the theorem.

### Moving the observation

Write $D_f(k,m)$ for the difference between the two sides of Jacobi, with fixed states $u,v$, input vector and collision index $\ell$. For an extra insertion $w$, abbreviate $D_{fY(w,h)}(k,m)$ to $D(h,k,m)$. Choose two auxiliary integers $a,b$. We first show that

$$
\sum_{i,j\ge0}(-1)^{i+j}{a\choose i}{b\choose j}
D\big(h-(i+j)n,k+in,m+jn\big)=0
$$

for sufficiently negative $a,b$. This is a finite sum by the bound on the observer. Its first coefficient is one. Every other term has a strictly smaller observer numerator. [Induction upwards](VOAProof/UnwrapResidue.lean) therefore shows that $D$ itself vanishes. The auxiliary integers need no uniform choice in this induction.

To see where the sum comes from, place $u,v,w$ at $x,y,z$. Insert the two factors $(x-z)^a(y-z)^b$. Expanding them outside, with $z$ the outer variable, gives precisely the sum above after stripping the leading powers and signs. The advantage is that we can now take the residues in a different order.

* In the first product, [move $u$ past the observer](VOAProof/FirstResidue.lean). Projected Jacobi applies. The term with $u$ outermost vanishes because $a$ is sufficiently negative. What remains is the collision of $u$ with $w$.
* [Move $v$ past that collision](VOAProof/SecondResidue.lean) in the same way. The two inner actions now occur in reverse order. Interchanging $u$ and $v$ treats the second product.
* In the iterate, $u$ and $v$ collide first. [Move this composite past $w$](VOAProof/InnerResidue.lean). Only finitely many nonzero states $u_{\ell+i}v$ occur, so [both integers can be chosen low enough](VOAProof/DeepResidue.lean) even for this step.

What is left is exactly the [Borcherds identity in the acting vertex algebra](VOAProof/ResidueBalance.lean), tested by the same linear map in each total degree. This is the point where the proof uses the multiplication we already know. No identity on the unknown interior products has been used without projection.

Lean carries this out entirely with finite binomial sums. [Moving a centre](VOAProof/MoveJets.lean), [combining powers](VOAProof/FuseJets.lean) and [restoring the two fractional powers](VOAProof/FinishJets.lean) justify the changes of expansion order. In particular there is no implicit exchange of two infinite sums.

The theorem removes the need to check any moving output independently. The [repeated-row argument](#why-every-order-two-move-has-a-reverse) below narrows the ordinary-output comparisons further.

## Exchanging two opposite pairs

There is a case in which we can prove the ordered identity directly. Start in the original theory $V$, go out along one twist row, and return. Take two states $y,w$ in opposite phases of the new theory $W$ and two states $u,v$ in opposite phases of $V$. Write $a,b,c,d$ for their weights. First suppose all four are quasi-primary, meaning $L_1$ kills each of them. The states **between** insertions are unrestricted.

Write $O$ for the outgoing field and $Z$ for the return field, with the branches used in [MovingFour](VOAProof/MovingFour.lean). Use matching vacuum normalizations for the invariant pairings. Let $k$ be an allowed outer mode on the fractional grid with $k\ge a+c$. Put $p=a+b+c-d-2-\ell$. The square brackets below identify a fixed state of $W$ with the corresponding state of $V$. Lean proves

$$
\sum_{j\ge0}(-1)^j\binom{\ell}{j}
  (Z_{k+\ell-j}(y)O_{p-k+j}(w)u,v)_V
=
\sum_{j\ge0}\binom{k}{j}
  ([y_{\ell+j}w]_{p-j}u,v)_V .
$$

Why can the order of multiplication change here? Read the four states from the other side. The [exchange calculation](VOAProof/ExchangeFour.lean) turns the two unfamiliar fields into two actions of $V$ on its known twisted module. The intermediate state can be a descendant, so reversing the picture contributes a whole binomial expansion. [Combining it with the outer sum](VOAProof/FoldFour.lean) changes the collision exponent to $L=\ell+c+d-a-b$ and the outer power to $k'=k+b-a-c+d$. Since $k'\ge b+d$, the opposite order vanishes by the lower bound on weights. [Twisted Jacobi](VOAProof/HorizontalOrder.lean) now contracts $v$ with $u$.

This still leaves the wrong pair contracted. Both contractions belong to the common fixed algebra. Move the outer states across the invariant forms and use skew symmetry. [Each resulting sum](VOAProof/ContractPair.lean) pairs $y_{\ell+j}w$ with $v_{L+j}u$ there. The two exponents agree because

$$2d-L-2-k'=2a-\ell-2-k.$$

The signs agree as well. [ExchangeFixed](VOAProof/ExchangeFixed.lean) finishes the comparison. Every sum truncates on the states involved.

This calculation uses the specified outgoing and return intertwiners. Below we identify the decoded action on the original row with these operators and isolate the other starting rows.

## Removing all four quasi-primary restrictions

[DescendantPair](VOAProof/DescendantPair.lean) proves the same identity with **arbitrary homogeneous states in the four prescribed phases**. The bound $k\ge a+c$ is unchanged. This uniformity matters because the decoder uses many collision orders and output degrees.

Write $D=L_{-1}$ and $H=L_1$. Every positive-weight state splits into a quasi-primary state and $D$ of a state one weight lower, provided $H$ kills weight one. Strong rationality supplies this last fact. [Average the splitting](VOAProof/PhaseInduction.lean) over the cyclic symmetry. Both pieces then lie in the required phase, since the averaging map commutes with every Virasoro mode.

Let $E(\ell,p,k)$ denote the difference of the two readings. Differentiating the first insertion changes the difference to

$$-\ell E(\ell-1,p,k)-kE(\ell,p-1,k-1).$$

Differentiating the second changes it to

$$\ell E(\ell-1,p,k)-(p-k)E(\ell,p-1,k).$$

[PairTranslation](VOAProof/PairTranslation.lean) proves these identities by shifting the index of a finite binomial sum. In the only term that decreases $k$, the first state also has weight one lower. So the bound still holds. This proves the formula for all inserted states.

Next move $D$ off the incoming state. [Translation covariance](VOAProof/TotalTranslation.lean) moves it onto the two insertions and leaves an $H$ on the testing state. We have kept the testing state quasi-primary until now, so that last term vanishes.

Finally move $D$ off the testing state. Adjointness puts $H$ on the result. Commuting it through either reading gives seven terms. Three have $H$ on one of the other states. Two involve their insertion weights, and two involve their derivatives. In the iterate, the first coordinate is the second coordinate plus the separation, so its square contributes three terms. The [finite Pascal expansions](VOAProof/WardJets.lean) turn them into the same expression as in the ordered product. Each term still meets the cutoff. [TestTranslation](VOAProof/TestTranslation.lean) therefore closes the fourth induction.

The proof uses only finite expansions. [PairVector](VOAProof/PairVector.lean) removes the testing state by nondegeneracy at the right weight and phase.

## Why every order-two move has a reverse

Think of the rows as stations. A product read at the ordinary row has an itinerary

$$k\longrightarrow i\longrightarrow 0.$$

The comparison asks whether two successive actions give the same reading as first multiplying the two insertions. There are three ways to repeat a station.

* If $i=0$, the last insertion belongs to the fixed algebra.
* If $i=k$, the first insertion belongs to the fixed algebra.
* If $k=0$, the journey starts in the ordinary row and ends there.

The first two cases follow from the mixed Jacobi identities. The third is the four-point calculation above, with one issue of normalization. That calculation uses the actual outgoing and return operators. The candidate action on a column was reconstructed by solving finite systems of linear equations. We need to know that it gives exactly the same operators, including their scalar factors.

[OriginalArrow](VOAProof/OriginalArrow.lean) checks the outgoing operator. On each diagonal the opposite-pair identity supplies the required readings against the chosen probe. [DecodePair](VOAProof/DecodePair.lean) recovers the coefficient by triangularity. The separating readings force equality. We already have equality on the return journey. [BaseOrder](VOAProof/BaseOrder.lean) projects the insertions to opposite phases and [LateBase](VOAProof/LateBase.lean) extends the identity by linearity. Only finitely many terms occur in each vector, so one can increase the cutoff to work for them all.

[DistinctCriterion](VOAProof/DistinctCriterion.lean) proves the equivalence in both directions. For the full twisted Jacobi identity it suffices to compare ordered readings along the itineraries with **three distinct stations**. Conversely, Jacobi implies all those readings. [DistinctRoute](VOAProof/DistinctRoute.lean) applies the criterion to reverse moves and to the middle column of the odd Leech comparison.

With two stations the list is empty. Every column therefore gives a genuine twisted module. The earlier results on irreducibility, positive weights and the integral summands finish the construction of the reverse move. This proves [two_way](VOAProof/SignReturn.lean) for every realized order-two edge of the route.

Apply this to the construction of Moonshine from Leech. The symmetry of the new theory fixes exactly the common subalgebra. Two involutions with the same fixed space agree here. Indeed, each preserves the nondegenerate invariant form and acts by minus one on the orthogonal complement of that space. Hence the reversing symmetry is the familiar Moonshine sign change. [SignReturn](VOAProof/SignReturn.lean) constructs a move along it back to Leech. [SignClass](VOAProof/SignClass.lean) transports the construction to every conjugate and combines it with the earlier destination theorem.

For larger orders real comparisons remain. Already with three rows the itineraries $1\to2\to0$ and $2\to1\to0$ must be accounted for. Even when the reverse move has been constructed, identifying a general current-free destination with Moonshine requires further work.

## Turning a twisted row around

The reflection construction needs a product of vectors from inverse twists. The invariant form on the original theory already tells us how to move an ordinary insertion across a pairing. We can ask the same question for a twisted row and its graded dual, the sum of the duals of its finite weight spaces.

Write $H_a=L_1^a/a!$. For $u$ of weight $p$ and numerator $k$, inversion prescribes

$$
\langle Y^*(u,k)f,x\rangle
 =(-1)^p\sum_{a\ge0}
 \langle f,Y(H_a u,(2p-2-a)n-k)x\rangle .
$$

Only $a\le p$ can contribute. Every term on the right shifts the weight of $x$ by the same amount. [DualShift](VOAProof/DualShift.lean) therefore transposes each mode on the graded dual, and [OppositeField](VOAProof/OppositeField.lean) assembles a linear field.

Why should the collision of two insertions still work? Inverting a product reverses the order. Inverting the collision also differentiates the product state. For a collision mode $s$, the [divided-power calculation](VOAProof/InvertedCollision.lean) in Lean gives

$$
 H_t(u_s v)=
 \sum_{a+b+r=t}{2p-s-2-a\choose r}
 (H_a u)_{s+r}H_b v .
$$

This uses LeanVOA’s comultiplication formula for $L_1$. Group the terms by the two descendant orders. In the twisted Jacobi sum the parameter $x=k/n$ need not be integral. Set $y=2p-s-2-a$. The coefficient at total extra collision order $d$ becomes

$$
 \sum_{i=0}^d(-1)^i{x\choose i}{y-i\choose d-i}
 ={y-x\choose d}.
$$

One can see the equality by expanding $(1+z)^y(1-z/(1+z))^x$. Lean uses the finite [reflected binomial identity](VOAProof/CrossBinomial.lean). The result has precisely the parameter required for Jacobi on the original row at the transformed numerator. Both product orders pick up the same overall sign as the collision. [OppositeJacobi](VOAProof/OppositeJacobi.lean) proves the full identity for the inverse twist, even when the automorphism has order strictly dividing the denominator.

## The actual product of inverse rows

The inverted row is simple. To see the key point, suppose a proper submodule of the graded dual is given. Stability under the energy operator lets us separate the finitely many weights of any one vector by polynomial interpolation. Some finite weight space must therefore be missed in part. Its annihilator supplies a nonzero vector in the original row. The inversion formula above, applied successively in the weight of the insertion, shows that the full annihilator is stable under every original mode. Simplicity forces it to be the whole row. Hence the submodule was zero. See [DualSimple](VOAProof/DualSimple.lean).

Uniqueness of the simple twist now [identifies the inverse row](VOAProof/InverseRows.lean) with this dual. Restrict both rows to the common fixed algebra. Take the original twisted action, exchange its two inputs, then move its output to the input side by the adjoint transformation. The invariant form turns the new output into an ordinary state of the original theory. This gives an actual intertwining operator $J$ over the fixed algebra.

Take any chosen nonzero lowest vector $x$ of weight $w$. A functional on that finite weight space can take value one on $x$. Let $y$ be the corresponding inverse vector. Testing against the vacuum reduces the exchanged action to the creation formula. The lowest weight kills the positive lowering powers. What survives is the pairing, times a nonzero phase. Since weight zero is just the vacuum line, rescaling $y$ gives

$$J_{2w-1}(x,y)=\mathbf 1.$$

This is [OppositePole](VOAProof/OppositePole.lean) with the normalization in [FrickePoles](VOAProof/FrickePoles.lean).

For the generator of a realized Fricke move from Moonshine, $w=1-1/n$. Give the vectors opposite charges as above. After the charge shift, coefficient $k$ comes from mode $k-2/n$ and has ordinary weight $1-k$. Negative weights vanish. Weight one also vanishes in Moonshine. The only surviving singular coefficient before adding oscillators is therefore the vacuum at $k=1$. Multiplying by the creation series gives the entire singular part

$$\frac{\mathbf 1}{z^2}+\frac{h_1\mathbf 1}{z},$$

where $h_1$ denotes the first creation coefficient. Lean allows any linear placement of the output and applies the formula to the placed vacuum. The outstanding question is whether one can assemble all the charged products compatibly, with the required embeddings and exchange laws.

## Can two nonzero opposite states have zero product?

[Every pair has a nonzero coefficient](VOAProof/OppositeLive.lean), even for sums across phases and weights. Suppose every coefficient vanished on some nonzero pair. With one input held fixed, Jacobi makes the space of such partners stable under the common fixed algebra. We can separate weights there and apply $L_1$ until just before the vector vanishes. [Doing this on each side](VOAProof/ShortOpposite.lean) gives a pair of nonzero homogeneous vectors killed by $L_1$.

Now the adjoint change of coordinate has only its first term, and the translation from exchanging the inputs pairs to zero in all positive orders. Vanishing would say that the inverse functional kills every single mode of every ordinary insertion on the first vector. Those vectors span its whole twisted row by twisted Jacobi and simplicity. This contradicts the choice of a nonzero inverse vector.

## Fixing the scale against the shared column

The construction of the opposite product used an isomorphism from the inverse row to the dual. Multiplying that isomorphism by a nonzero scalar changes the product. The destination already has a multiplication. Can we make the two choices agree on their overlap?

Let $H$ take the neutral column of the first row back to the destination $W$, killing the other columns. Let $P$ place the opposite phase of $W$ into the inverse row, and let $Q$ be the invariant form of $W$. We want a dual identification $D$ satisfying

$$\langle D(Pw),x\rangle=Q(w,Hx)$$

for every $w$ and $x$. The right side defines a map of modules over the common fixed algebra. [PullPair](VOAProof/PullPair.lean) proves this by pulling a finite sum of weight functionals back along $H$ and commuting that pullback with the inverted modes.

Start with any identification. The new map, transported through its inverse, could in principle land anywhere in the inverse row. But each phase of that row occurs just once as a simple module over the common algebra. [CellScalar](VOAProof/CellScalar.lean) projects the map to each phase. All the wrong projections vanish. On the right phase, take an eigenvector in one finite weight space. Its fixed-algebra modes span the phase, so the same scalar works everywhere.

The scalar is nonzero. Choose a homogeneous vector surviving $H$, take a functional detecting its image, represent it by the invariant form of $W$, and average into the opposite phase. The value is unchanged. [AlignColumn](VOAProof/AlignColumn.lean) now gives the desired $D$.

[ExtendOpposite](VOAProof/ExtendOpposite.lean) checks what this means after exchanging the inputs. Projection commutes with every translation term. In the adjoint formula the displayed pairing identifies each term of the finite descendant sum. The exchanged product therefore agrees coefficient by coefficient with the return operator built from $H$. A single normalization serves the entire row.

## One product meets all three tests

There were three reasons to choose the scale of an opposite-row product. It has to agree with the returns to the original theory. It must put the answer in the correct phase. And the reflection calculation needs the vacuum with coefficient one. The choices might have conflicted.

[GridOpposites](VOAProof/GridOpposites.lean) starts with **any** grid with matched forms. For every row, including one that is its own inverse, it finds a product with the inverse row. After exchanging inputs on the specified branch, every return agrees exactly with the prescribed operator. In particular, taking both inputs in the shared column gives the original destination multiplication there.

To see why phases work, write $r$ and $a$ for the lifts on the two rows. We need

$$\langle D(ay),rx\rangle=\langle D(y),x\rangle.$$

Averaging gives this identity on the shared column. Consider all $y$ for which it holds against every $x$. The adjoint formula and covariance of the two lifts make this space stable under every twisted mode. It contains a nonzero vector, so it is the entire inverse row. [ProductPhase](VOAProof/ProductPhase.lean) carries the identity through the full change of coordinate. In either order of the product the two input phases multiply to give the output phase.

Finally, [GridPoles](VOAProof/GridPoles.lean) proves that for every realized Fricke move from Moonshine one can keep **that very operator** and get both singular terms. We rescale only the partner of the chosen ground vector. The identities with all the previously prescribed returns stay intact.

This constructs the products of opposite rows over the common fixed algebra. Products of general nonopposite rows and their simultaneous exchange laws are still needed.

## The charge shift keeps every coefficient

For charges $(p,q)$ and $(u,v)$, put $m=4n-1$. Their inner product is

$$\delta=\frac{pu}{2n}+\frac{qv}{2nm}.$$

[ChargedSupport](VOAProof/ChargedSupport.lean) shows that on inverse rows with allowed labels, every nonzero coefficient has index $\delta+k$ for an integer $k$. The reason is weight conservation. Both inputs have integral total energy. The sum label lies in row zero, where the charge contribution alone is integral. The ordinary output has integral weight. Subtracting the three energy equations leaves exactly the displayed shift. Decomposition into weights extends the argument to every vector in the indicated phases.

Thus after shifting, no nonzero coefficient is discarded by restricting to integer modes. For two nonzero inputs there is a last nonzero mode by truncation. Its value survives dressing by the whole creation series, since every correction uses a higher mode. [ChargedLead](VOAProof/ChargedLead.lean) proves this for arbitrary injective placement of the output. Here the oscillators of the inputs start in their ground states. The two row vectors themselves can be arbitrary descendants.

## A space in which to put the products

Set $m=4n-1$. The allowed exact charges have a particularly simple description. Take any pair of integers $(a,b)$ and put

$$p=a-b,\qquad q=m(a+b).$$

The row is $a$ modulo $n$ and the column is $b$ modulo $n$. [ExactMomenta](VOAProof/ExactMomenta.lean) checks both directions, including shifts by periods. Every allowed pair of exact charges occurs once.

For each lattice point take its coefficient space and allow polynomial oscillators of two colors, one variable of each color at each positive frequency. States are finite sums. A creation operator multiplies by its variable. The corresponding annihilation operator differentiates and multiplies by the frequency and the level. The levels are $2n$ and $2nm$. The two zero modes multiply by $p$ and $q$.

[OscillatorModes](VOAProof/OscillatorModes.lean) proves the Heisenberg commutation relations directly. [CurrentPeaks](VOAProof/CurrentPeaks.lean) proves truncation and identifies the entire space of highest vectors at any given pair of charges. Indeed, the two zero modes select the lattice point, and vanishing of all positive modes makes the oscillator polynomial constant. This gives room for the inserted vectors and rules out extra highest vectors at the same charges.

[GridSpace](VOAProof/GridSpace.lean) now takes the coefficient spaces from the actual grid of a realized move. The common algebra acts separately on every oscillator coefficient. [GridPlacement](VOAProof/GridPlacement.lean) proves that its actions agree with the original ones under the embeddings. At charges $(-1,m)$ we get exactly the first moving phase of the original theory. At $(1,m)$ we get exactly the integral part of the first twist. For the latter equality the spin law puts every integral weight in column zero, and the weight rule puts every vector of column zero in the sum of integral weights.

## What the reflection still needs

There is a useful distinction between finding the two states and multiplying them inside one algebra. The space above now contains the states. The common fixed algebra acts on their coefficients, and the two currents act on their oscillators. [NeutralPlacement](VOAProof/NeutralPlacement.lean) identifies the entire space of simultaneous highest vectors at charge zero with the common algebra. Its vacuum gives a distinguished constant polynomial. Applying the two creation operators of frequency one gives the two current states.

The remaining question is whether these actions extend to a compatible multiplication. [RoomConditions](VOAProof/RoomConditions.lean) specifies the required currents, fixed action, projections, weights and stress vector. [RoomPair](VOAProof/RoomPair.lean) specifies one more restriction. On the phases at opposite charges $(2,0)$ and $(-2,0)$, require the constructed opposite product with its creation series, up to a single nonzero scalar. This restriction makes sense before knowing the multiplication elsewhere.

Why is that enough? The partner has total weight one. The double pole gives a nonzero multiple of the distinguished vacuum, whatever the allowed scalar. The two zero modes read off the charges, and all higher positive current modes kill the two vectors. [GiveSummands](VOAProof/GiveSummands.lean) combines these facts with the three embeddings to supply the data for reflection.

[RoomRoute](VOAProof/RoomRoute.lean) separates two assertions. For each realized Fricke move from Moonshine, `input_exists` supplies the grid, forms, opposite product and neutral embedding. The theorem `full_of_room` still requires an extension to compatible fields for one such choice per relevant symmetry, the Leech identifications and the group comparison. In particular, building this space and its opposite product leaves the exchange laws for general products open.

## Why each energy level is finite

The full space now has a proved integer grading. A monomial with $r_{c,j}$ copies of color $c$ at frequency $j+1$ contributes

$$D=\sum_{c,j}(j+1)r_{c,j}.$$

If the coefficient in the row has weight $h$, the total energy is

$$k=h+\frac{p^2}{4n}+\frac{q^2}{4nm}+D.$$

The phase rule cancels the fractional part of the charge contribution. Thus $k$ is integral. Looking at each coefficient separately reduces independence of the energy levels to independence of the weights in one row. Every vector splits as a finite sum of homogeneous vectors.

All four terms have nonnegative real part. At a fixed level $k$ the two charges are bounded, and $D$ is at most $k$. No oscillator of frequency above $k$ occurs and each remaining multiplicity is at most $k$. [OscillatorDegree](VOAProof/OscillatorDegree.lean) proves finiteness by recording just this finite array. For each possible array and charge the remaining row weight is fixed and its space is finite-dimensional. [RoomGrades](VOAProof/RoomGrades.lean) embeds the entire level into this finite product.

At energy zero both charges vanish and the polynomial is constant. Only the neutral highest space remains. The action of the fixed conformal vector identifies its weight-zero part with the vacuum line in the fixed algebra. These conclusions require no extension of the multiplication.

## The ordinary comparison also controls every column

There is a direct link with [odd Leech recognition](OddLeech.md#one-tensor-theorem-would-cover-every-odd-order). Suppose the ordinary tensor correspondence holds for the common fixed algebra of a realized move. It supplies both original algebras with their multiplications and gives simple objects for the simple ordinary modules. To align the column labels we take an appropriate generator of the second cyclic group. This preserves its order and fixed space.

[ColumnCorrespondence](VOAProof/ColumnCorrespondence.lean) then proves the joint Jacobi identities on **every column**, for the actual reconstructed operators. Applying the reverse construction gives a reverse cyclic move, with all powers accounted for. This argument needs the correspondence only over that one fixed algebra. A theorem giving it for all strongly finite algebras would therefore give reversal of every good cyclic move. Constructing the correspondence is still open.

## The stress vector and the second input

[RoomLaws](VOAProof/RoomLaws.lean) groups the exact charges into sectors by their finite labels. Their projections preserve energy, are mutually orthogonal and sum to the identity. Each current mode numbered $r$ changes energy by $-r$. The sum of the fixed stress vector and the two quadratic oscillator terms is neutral and has energy two. The theorem `Laws.conformal` uses these facts to construct the conformal data from the remaining field identities, including the Virasoro and translation identities.

There is also a unique way to pass creation operators on the second input through a charged product, given its values on constant polynomials. Write $U_{c,r}$ for creation of color $c$ at frequency $r>0$ and $a_c$ for the corresponding charge of the first input. The current commutator requires

$$J_k(x,U_{c,r}y)=U_{c,r}J_k(x,y)-a_c J_{k-r}(x,y).$$

[RightOscillators](VOAProof/RightOscillators.lean) proves that these instructions commute. Removing the last oscillator in any order therefore gives the same result. The resulting bilinear modes preserve truncation and the weight rule. For a single monomial the last nonzero coefficient survives whenever the creation operators are injective. If the charge is nonzero, the second term moves that coefficient to a later mode where the first term vanishes.

`ChargedPairs` constructs the truncated bilinear product for opposite placed
charges and checks nonvanishing and the energy rule. `NormalOscillators`
extends modes on the first input to oscillator words by normal ordering,
including independence of ordering and uniqueness under that rule. These
calculations leave compatibility of the resulting fields to be proved.
