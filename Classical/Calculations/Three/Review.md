# Independent checks of the passage from three levels to a symmetry

*15 December 2026 · Summary of separate AI reviews, edited for the research record. Human review remains open.*

[Arithmetic paper](../../Papers/ThreeEnergies.md) · [Potts paper](../../Papers/PottsFromTraces.md) · [Four-prime check](README.md)

## What the argument needs

The positive real algebra must satisfy all four ordered trace identities. A stress with three intermediate levels also needs a one-dimensional energy-two space for the arithmetic classification. At a positive local maximum, the constrained Hessian supplies this last hypothesis. For the second paper one may start directly with a nontrivial split whose intermediate energies lie in the prescribed Potts set.

## Where a false conclusion could enter

1. **Counting the endpoints.** In the seventh trace on the primary space the centered stress contributes $-3a^7/4$. The zero-level multiplicity remaining after removing the two stress lines is $k-1$. The [independent calculation](check_levels.py) recovers the cleared factorization by interpolation. The [four-prime test](conjugates.py) checks rationality without either symbolic resultant. A further finite-field test used the multiplicity polynomial and allowed algebraic charges before reduction. It returned the same surviving positive row.
2. **Support after projection.** Subtract the projections onto the specified spans of commutators before using the vanishing blocks in §2. An arbitrary spectral projector need not preserve the zero pattern. The corrected generators kill $e$ and their blocks on $H$ are $[R_z,U_x]$. The residual has nonnegative squared mass in the $D,D$ block. The polynomial expression for it is nonpositive on the whole spectral interval and vanishes only at six.
3. **Counting the dimension.** The sum in §3 counts ordered pairs. Its value is 1,454,408. The level $2h$ contributes through the particular span in (4), even if the full eigenspace is larger. Setting the multiplicity at six to zero forces a noninteger. This is the step that gives existence.
4. **Rank and complex structure.** Polarize the commutator identity at $f$ before restricting the skew map to $H$. The actions of $C$ then commute with the restriction. The two slice estimates use separate bounds for $C'$ and $H$, so their images need no mutual orthogonality. The symmetric bound is below 62. For the later compression to $D$ use the value 690, the slice norm squared 104 and the upper bound $924/13$.
5. **Polarization.** The residual can be a nonzero alternating four-form. A middle transposition changes its sign. Replacing it by zero on arbitrary slots would be unjustified. The contribution from the six-eigenspace is negative because the skew pairing here is complex bilinear.
6. **Root reconstruction.** The identity is needed on the entire space of matrices. Pairing with every rank-one projector in each slot, followed by complex linearity, gives that identity. The [direct contraction check](../../AxisMoments/root_graphs.py) gives [seven vanishing squared norms](root-check.txt) and positive values on all seven sign-error controls. The [root argument](../../AxisMoments/RootExtraction.md) also uses five-index symmetry, simultaneous diagonalization and positivity.
7. **Counting the axes and extending the action.** The half-energy line on the complex space is unique. The absolute pairings eight and at most two recover the endpoints regardless of common phase. The rotations act on the whole table by faithfulness in §8. That conclusion needs the $D$ and $A$ blocks.

The [exact script](potts_check.py) checks the rational identities. [The original counts](../../AxisMoments/root_counts.py) check overlaps and multiplicities. Please check the [commutator identities](../GlobalSeven.md) used to pass from the four trace laws to the skew operator calculation. These papers have no Lean certificate.
