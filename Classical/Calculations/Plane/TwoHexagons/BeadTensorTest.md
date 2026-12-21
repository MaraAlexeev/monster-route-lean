# A replacement for the bead representation

[The sign obstruction](BeadSignTest.md) · [Exact check](bead_tensor_test.py) · [Transcript](bead_tensor_test.txt)

Keep the [binary and repaired ternary modules](BeadCharacters.md) fixed. These two representations force at least **26 copies of the bead sign** in any compatible bead representation. The previous choice had zero. A new candidate with 30 passes the three pairwise tests and a stronger test on equal spectator types. On unequal types a separate necessary test leaves [two allocations out of 96](#the-unequal-types). Simultaneous compatibility remains open.

## What the three unused cubes contribute

Label each of the three commuting spectator axis groups by its irreducible type. Write $0,1,2$ for the trivial, sign and standard representations of $S_3$, of dimensions $d_i=1,1,2$. Here $H$ consists of zero-total shifts and all bead permutations, and $C$ allows all shifts. Write $p$ for the [corrected cycle](BeadCharacters.md) of the three spectator cubes and $\sigma$ for the interchange of cubes 3 and 4. On the subspace transforming by the sign of $H$, the verifier finds

| Spectator type | Multiplicity | Dimension |
|---|---:|---:|
| $000$ | 1 | 1 |
| $111$ | 3 | 3 |
| $222$ | 4 | 32 |
| All remaining types | | 48 |
| Total | | 84 |

These numbers apply to every simultaneous choice of bases for the specified $A$ and $J_0$ representations. Indeed the rank calculation in [the sign test](BeadSignTest.md) determines the $J_0$ multiplicities on cubes 3 and 4 up to four pairs of exchanged rows. When the two labels agree, their interchange preserves the multiplicity space and acts on $J_0$ by the outer automorphism. This forces equality within each exchanged pair. On this known module take the inner product over $H$ and the axis group of cube 2 with the sign and the relevant spectator character. The verifier checks every possible column when the fixed-point data are ambiguous.

The last 48 dimensions split into triples of equal size cyclically interchanged by $p$. Exactly 16 dimensions are fixed. On each of $000$ and $111$, the operation $\sigma$ preserves the subspace and conjugates $p$ to its inverse. The two nonreal eigenvalues therefore occur equally often. An odd dimension leaves at least one fixed vector in each subspace.

On $222$ identify the three standard factors using $p$. This is consistent because $p^3=1$. The action is the cyclic tensor permutation times an order-dividing-three operator on the multiplicity space, by Schur's lemma. The permutation on the eight tensor basis elements fixes two and interchanges two triples cyclically. Its three eigenvalue multiplicities are $4,2,2$. Each of the four eigenvectors in a basis of the multiplicity space thus contributes at least two fixed dimensions. The lower bound is $16+1+1+8=26$.

## A candidate passing the equal-type tests

On equal type $iii$, factor off the three spectator representations. The remaining multiplicity space must be a $C$ module $M_i$. Its restriction to $H$ is calculated from $J_0$ exactly as above, now at each class. Its character at $pu$ for $u\in U$ is constrained by $A$. Indeed take $p$ followed by spectator permutations with product $w$ under the chosen identifications, and also apply $u$. Only the three equal types contribute. The trace is

$$
\sum_i \chi_i(w)\,\mathrm{tr}_{M_i}(pu).
$$

The cyclic trace on three tensor factors gives the single character $\chi_i(w)$. Taking inner products on $S_3$ recovers each of the three required values from the binary action. For the fixed-point calculation the spectator cycle has fixed vectors $(x,x,x)$ with $wx=x$, after identifying coordinates. Their binary norm is the norm of $x$. Cubing the cycle instead acts by $w$ on each of the three factors up to conjugacy.

The three columns of `same` in the [script](bead_tensor_test.py) specify candidate modules $M_i$ by the 53 bead characters of [the original calculation](BeadCharacters.md). Each passes the tests on $H$ and $pU$. The proposed full character $\chi$ on $C$ must restrict on $H$ to the original ternary character $\chi_J$. On either other coset it must equal $\sum_i d_i\chi_{M_i}$, since the unequal types contribute zero. Equivalently,

$$
\chi=\sum_i d_i\chi_{M_i}
+\frac13\operatorname{Ind}_H^C\left(\chi_J|_H-\sum_i d_i\chi_{M_i}|_H\right).
$$

The expression in parentheses is invariant under conjugation by $p$. The verifier checks this formula by Frobenius reciprocity, including both members of a conjugate pair together. It verifies nonnegative integral multiplicities and the original comparisons on $H$ and $K$. The new multiplicities are printed in the [transcript](bead_tensor_test.txt). The original negative test remains as a control.

This checks the equal types and the aggregate character. It does not construct compatible intertwiners on the full spaces or prove the unequal types all fit. Run `python3 -B bead_tensor_test.py /path/to/ctbllib-1.3.11.tar.gz` next to the sign test and its dependencies.

## The unequal types

There is a further restriction on how to join the **binary and ternary** modules, independent of the new choice on $C$. It reduces the ambiguity in the previous [450-class comparison](BeadCharacters.md#why-the-two-unused-cubes-matter).

First label cubes 3 and 4 by types $b,c$. Recall that the restriction to $F$ specifies the $J_0$ rows except for the four pairs of identical restrictions in the [rank check](BeadSignTest.md). If $b=c$, swapping the cubes forces equal multiplicities within each exchanged pair. Otherwise the choice for $b,c$ determines the choice for $c,b$ by the outer automorphism. This leaves just six decisions. In the last two columns count how many copies go to the first row of the indicated pair.

| Types $b,c$ | Row pair | Total | First possibility | Second possibility |
|---|---|---:|---:|---:|
| 0,1 | 13,14 | 1 | 0 | 1 |
| 0,2 | 8,9 | 2 | 2 | 0 |
| 0,2 | 39,40 | 1 | 1 | 0 |
| 1,2 | 8,9 | 1 | 1 | 0 |
| 1,2 | 13,14 | 1 | 1 | 0 |
| 1,2 | 42,43 | 1 | 1 | 0 |

There are $2\cdot3\cdot2^4=96$ allocations before using the cycle. Only the displayed two survive the following test. They differ by swapping every paired row at once. In particular the two copies in the second line cannot split, and the choice on the first line forces the other five. The original auxiliary allocation in `bead_spectators.py` fails this test.

**Test.** Fix $h\in H$. For each ternary character row, evaluate its character on $h$ times each class of the axis group at cube 2. Project onto each of the three irreducible types $a$ there by the ordinary $S_3$ character inner product. Summing with the allocated row multiplicities at $b,c$ gives the trace $T_{abc}(h)$ on the multiplicity space of the triple $a,b,c$. The cycle $p$ forces

$$
T_{abc}(h)=T_{cab}(php^{-1}).
$$

The [checker](bead_orbits.py) keeps the same allocation for all 33 classes of $H$. When the class of a ternary matrix is ambiguous, it allows every assignment consistent with the fixed-point and power tests, discarding nonintegral projections. It requires a single assignment at each class to work for all 27 triples and all the way around its cycle. The reversed cyclic labeling gives the same two possibilities.

**Follow-up.** The cycle test alone leaves possible inconsistencies between classes. The [matrix and class calculation](BeadOrientation.md) resolves them for every row used here. The [two-triangle argument](TwoTriangles.md) explains why the two lists describe the same trace data after changing all the labels together. Matching the full groups remains open.

Run `python3 -B bead_orbits.py /path/to/ctbllib-1.3.11.tar.gz` with the files above. The [transcript](bead_orbits.txt) includes the earlier candidate as a negative control.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
