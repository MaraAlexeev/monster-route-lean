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
