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

The theorem `opposite_grounds` supplies both nonzero ground vectors. The missing operation is visible even in this small table. To obtain reflection by a pair of currents, the coefficient of the second-order pole in their product must be nonzero for a suitable choice of vectors. The two given multiplications do not evaluate that product. We still need compatible mixed fields and the embeddings into the common charged algebra.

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
