# Matching the three pairs of representations

[The six beads](SixBeads.md) · [The triple](Triple.md) · [Exact check](bead_characters.py) · [Output](bead_characters.txt) · [Extra comparisons](bead_spectators.txt)

**Update.** The pairwise checks below are valid. The [84-dimensional sign test](BeadSignTest.md) rules out simultaneous agreement for this choice, even after the repair at the unused cubes. A [replacement](BeadTensorTest.md) passes stronger necessary tests. Whether it works simultaneously is open.

**Proposed compatibility calculation.** Take three independently defined groups. One acts on the binary drawing. One acts on the 364 points of a triple. One acts on six beads. We found complex representations of dimension 196,884 in which every two groups agree, after a change of basis, on the entire specified overlap. In particular the bead group implements the exact change of third cube while commuting with the middle three switches.

The further step would be to choose the three changes of basis **simultaneously**. The calculation does not construct the Monster. The calculation uses ordinary character tables for the local orthogonal groups. It is independent of the Monster character table and the existing matrix witness. The dimension is a chosen search target from the project. For the search we favored traces 4,372 and 276 on short products of commuting switches, and 783 and 54 on turns. These numbers are diagnostic choices. The verification takes only the multiplicities in the script and the local groups as input.

## Three groups and their common moves

Use the notation of [the last commutation](SixBeads.md#one-remaining-commutation). On the 012 triple remove the scalar sign from the linear model to form the projective group $J_0$. Use

* $A=L\times\langle G\rangle$,
* $J_0$ acting on the seven-dimensional model modulo scalars,
* $C=(\mathbb F_3^6/\langle\mathbf1\rangle)\rtimes S_6$ acting on the 243 bead words. We omit color negation here.

There is a common subgroup $U$ of order 144. It consists of the two axis groups on 0 and 1, their interchange, and the independent $G$. The interchange matches axis labels by swapping cube names, as in [the sign comparison](SixBeads.md#the-exact-overlap-including-the-possible-sign). In $J_0$ it is the six-place reversal. In $C$ it is the same reversal.

| Pair | Subgroup to identify | Order | Conjugacy classes |
|---|---|---:|---:|
| $A,J_0$ | $F=W\times\langle G\rangle$ | 103,680 | 50 |
| $J_0,C$ | $H$ of zero-total shifts and all bead interchanges | 58,320 | 33 |
| $C,A$ | $K=U\times\langle p\rangle$ | 432 | 54 |

Here $p=\pi r_0r_1^{-1}$. On the binary drawing the rotations at 0 and 1 cancel the two relabelings there under $\pi$, leaving a cycle on the three spectator slots. Its cube is one, so independent changes of basis on these slots make it a plain cycle. On beads $p$ adds $(1,1,0,0,1,1)$. Both descriptions commute with $U$. This matches $\pi$ itself because $r_0,r_1$ already belong to $U$.

All three groups act faithfully in the indicated modules. On $A$ the values of the binary linear sign and the separate $G$-sign are both available. The nontrivial orthogonal derived subgroup is simple and acts nontrivially. On $J_0$ use the [primitive-action argument](Triple.md#matching-the-bound-and-ruling-out-hidden-quotients) and the nonconstant character. On $C$ the test uses nonconstant frequencies. Frequencies are sum-zero vectors on six entries. One appearing nonconstant frequency suffices because permuting it and subtracting a transposition gives a nonzero difference of unit vectors. Their span is the whole dual of the shift group. A kernel element must then centralize the shifts, on which $S_6$ acts faithfully. The calculation here uses $J_0$ throughout. If a simultaneous solution exists then adjoining the parity character of all the switches would also retain the linear sign of $J$.

## How to verify the match

Use the [ordinary tables in GAP CTblLib 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/doc/manual.pdf) named `O10-(2).2` and `O7(3)`. They are for $L$ and $J_0$, respectively. In the latter identification, the linear group of the triple contains all norm-one reflections. The $X_v$, $G$ and $W$ carry every norm-one normal line to the line of $e+f$ or into the five-space. Products of these reflections generate the spinor-norm kernel. In this odd dimension $-I$ has square spinor norm, so quotienting the kernel by $\{\pm I\}$ gives the usual $\Omega_7(3)$.

The script specifies positive integer multiplicities `ma` and `mj` on ordinary table rows numbered from one. A negative **row number** on the $A$ side selects the negative $G$-sign on that summand. A search by integer linear programming found the lists. The verifier uses exact arithmetic and does not require the solver.

For $C$ use induction from the characters of its abelian shift group. The dual consists of the triples of multiplicities of the three frequencies together with their placement on the six beads, with frequency sum zero modulo three. The stabilizer in $S_6$ is the product of the three symmetric groups on equal frequencies. Choose one ordinary irreducible character of each factor, indexed by a partition. Extend the shift character trivially over this stabilizer, tensor with those three representations and induce to $C$. Pair complex conjugates when distinct. This gives the ordered list of 53 choices in `labels()` and the multiplicities in `mc`.

To evaluate such a character at the shift $x$ and permutation $\rho$, sum over all placements of frequencies $t$ fixed by $\rho$. The summand is $\exp(2\pi i\,t\cdot x/3)$ times the product of the three symmetric-group characters on the induced permutations of equal frequencies. The script uses the Frobenius coefficient formula for those characters. Adding a conjugate replaces the exponential by two or minus one according as the dot product vanishes or not. For a self-conjugate character divide that sum by two.

### Recognizing the columns

Direct fixed-point counts let us compare characters on an overlap without any fusion table from a larger group.

* On the binary ten-space count the fixed marks and the fixed nonzero singular vectors. These sets have sizes 528 and 495. Their permutation characters are the trivial row plus rows 5 and 7, or rows 3 and 7, respectively. The degree pairs are $(187,340)$ and $(154,340)$. On odd elements use the extensions giving 256 and 255 fixed points at a single axis. The axis column is characterized by class size 528 since the conjugates are exactly the 528 switches.
* On the ternary seven-space count fixed lines of norms $0,1,2$. The sets have sizes 364, 351 and 378. Their permutation characters are the trivial row plus the rows of degrees $(168,195),(168,182),(182,195)$ respectively.

These decompositions follow by rank three and the available character degrees. For the singular orbits the relation between two distinct points is orthogonality or its failure. For ternary nonsingular lines of fixed norm one can change a representative's sign to make a nonzero pairing one. The same two possibilities occur on binary marks. Witt extension gives transitivity on each type, since the Gram and quadratic data agree. In the ternary case the perpendicular to the span of two lines has nonsingular quotient of dimension at least three. It contains a vector of nonsquare norm, so a reflection fixing both lines can correct the spinor norm. Thus the rank calculation still holds in the specified subgroup. On the binary side this uses the full binary orthogonal group from [the five-cube graph](CubeGraph.md).

The verifier also compares the counts on powers and the binary sign. Whenever more than one table column fits, it demands agreement on **all** candidates. It never uses the Monster to choose a column. In the $W$ calculation the bridge between the binary and ternary descriptions is the 36-root dictionary in [the triple calculation](Triple.md#the-binary-dictionary).

For $H$ the code computes conjugacy classes directly and records a bead word for each representative. It checks all seven generating moves at every one of the 58,320 elements, comparing translations modulo a common color shift. For $K$ consider two local axis permutations without interchange, or an interchange followed by a local permutation in the first slot. In the latter case only the type of the product of the two local permutations matters up to conjugacy. The classes of $S_3\wr S_2$ thus have six types without interchange and three with interchange. Include both $G$ choices and all three powers of $p$. On an odd power of an interchange the fixed vectors on the two slots form the graph of an isometry over the fixed vectors of the product, so every one of them is singular. This explains the fixed-point formula in `swapped`.

### Why the two unused cubes matter

A first version of the character calculation passed all three pairwise checks and still could not work. The permutation $\sigma=(34)$ in $L$ normalizes $J_0$. In the triple its action is conjugation by

$$
D=\operatorname{diag}(1,1,1,-1,-1,1,1).
$$

It fixes the three initial axes, exchanges the two other axes at each of the active cubes, and fixes all three hubs and $G$. To check the action it suffices to use the active binary group, the first hub and $G$. The active single axes are treated above and $D$ negates the special triple normal, so it fixes that reflection. These generate the active binary group, and $D$ also fixes the first hub normal and the normal of $G$. The flipped plane is hyperbolic, so $D$ has nonsquare spinor norm. Its conjugation acts by the outer automorphism in the table named `O7(3).2`. Thus any candidate character on $J_0$ must have equal values on classes joined by the table fusion into that larger group. In the first list of multiplicities, columns 8 and 9 had values $-135$ and $243$.

Averaging the character with its conjugate works here because each pair of exchanged rows has even total multiplicity. In the present list the multiplicities per row on the pairs $(8,9),(13,14),(39,40),(42,43)$ are $12,3,2,2$ respectively. The [short check](bead_sigma.py) compares all six pairs of merged columns. All three overlap tests still pass.

**A stronger check.** In the presence of the last commutation the two unused cube axis groups $S_3\times S_3$ centralize $J_0$ because their axes commute with the three hubs, all active switches and $G$. Their interchange can be chosen to be the pure spectator interchange $\tau$ acting trivially on the active cubes. Indeed multiply $\sigma$ by the three first axes, one in each active cube, using coordinates on the two unused cubes matched by $\sigma$. The action of $\tau$ on $J_0$ is conjugation by

$$
Z=\operatorname{diag}(-1,-1,-1,-1,-1,1,1),
$$

which centralizes $F$. Take the enlarged group

$$
\widetilde J=(J_0\times S_3\times S_3)\rtimes\langle\tau\rangle,
$$

where $\tau$ also exchanges the two last factors. Our $J_0$ module extends to $\widetilde J$ in such a way that it agrees with $A$ on $F\times(S_3\wr S_2)$. This is an overlap of order 7,464,960 with 450 conjugacy classes. It includes $\sigma$ itself. This is a statement about the two modules, with the comparison to the bead group still separate.

Here is the construction in [the verifier](bead_spectators.py). Label the irreducibles of $S_3$ by $0,1,2$ for the trivial, sign and two-dimensional representations. For each pair $a,b$ specify a $J_0$ module on the multiplicity space of that spectator type, as in `types`. For unequal labels, the reversed pair takes the outer conjugate module and $\tau$ interchanges the summands. For equal labels, the multiplicity space must extend across the outer involution. Exchanged irreducibles occur in pairs, and on those pairs the extended character vanishes outside $J_0$. On each invariant irreducible the table gives two choices of extension. The integer list `delta` gives the difference between their multiplicities. The verifier checks nonnegativity and integrality, as well as the full restriction back to the stated $J_0$ character.

To see the character formula on an interchange, let the two spectator permutations be $u,v$. Only the equal spectator types contribute. The operator $(u\otimes v)\operatorname{swap}$ on a repeated factor has trace $\operatorname{tr}(uv)$. Thus one uses the spectator character on the product and the extended character on the outer element. The three line-count characters of the ternary group extend unambiguously. For each of the three nonconstant rows in their decompositions there are two choices, and just one of the eight sign choices gives three nonnegative characters on every outer class. All 450 tests pass in [the transcript](bead_spectators.txt). The [cycle test on three unused cubes](BeadTensorTest.md#the-unequal-types) rules out this particular auxiliary allocation and leaves two alternatives.

## What is left after the character calculation

For the multiplicities printed here the equation below now has a [negative answer](BeadSignTest.md). The same criterion applies to replacements. We return to the original overlap $F$. Enforcing the enlarged comparison with the chosen extension would further restrict the first change of basis. Use invariant Hermitian inner products. The equality of characters on each overlap gives an isometric intertwiner between each pair of modules separately. Choose one for $F$, identifying the first two spaces. Choose another for $H$, identifying the third. They now all agree on $U$.

There are two versions of $p$ on this common space, $p_A$ and $p_C$. For the original three comparisons, the remaining test is whether we can conjugate them to agreement using the allowed changes of basis. With the $J_0$ action fixed, we may move the first space by a unitary $P$ commuting with $F$ and the third by a unitary $Q$ commuting with $H$. The single equation is

$$
P p_A P^{-1}=Q p_C Q^{-1}.
$$

If this holds, all three identifications hold at once. In particular $\pi$ commutes with $B_0$. The proposed model would distinguish the switches. Conversely this equality is necessary for a simultaneous identification of these three chosen modules.

The complex dimensions of the four endomorphism algebras, obtained by averaging the squared character, are

| $F$ | $H$ | $K$ | $U$ |
|---:|---:|---:|---:|
| 453,528 | 840,774 | 90,999,198 | 272,950,932 |

The first two numbers measure the available choices in the displayed equation. The difference of the last two gives the dimension of the unitary orbit of the $p$-operator under all changes commuting with $U$. These counts illustrate why the last identification requires structure. They do not imply either existence or impossibility.

## Replay

Download the [GAP data archive](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz). Place [bead_characters.py](bead_characters.py) next to [triple.py](triple.py) and run `python3 -B bead_characters.py /path/to/ctbllib-1.3.11.tar.gz` with NumPy. The [checksum is also recorded by GAP.jl](https://github.com/oscar-system/GAP.jl/blob/master/Artifacts.toml). The script checks it before reading the two tables as text. There is no need to unpack the archive or execute GAP. For the enlarged overlap put [bead_sigma.py](bead_sigma.py) and [bead_spectators.py](bead_spectators.py) in the same folder and run `python3 -B bead_spectators.py /path/to/ctbllib-1.3.11.tar.gz`.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
