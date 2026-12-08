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
