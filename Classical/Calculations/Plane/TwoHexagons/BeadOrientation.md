# Reading the ternary classes from two triangles

[Main argument](TwoTriangles.md) · [The two possible allocations](BeadTensorTest.md#the-unequal-types) · [Exact check](bead_orientation.py) · [Transcript](bead_orientation.txt)

**There is one allocation up to relabeling.** The ambiguity in reading the ternary character table can be settled on a single shifted six-cycle. Its square consists of two triangles. A symmetry exchanging two perpendicular triples of vectors fixes the relative signs, together with an integrality check.

Use the [GAP Character Table Library entry for the group](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/O7%283%29.html) and the [pinned table and row conventions](BeadCharacters.md#replay) of the earlier calculation. Work in the group $H$ of bead permutations and zero-total shifts modulo a common color. Take

$$
w=((2,1,0,0,0,0),(123456)),\qquad u=w^2.
$$

Use the multiplication convention of the bead verifier. Write $\bar w,\bar u$ for the elements obtained by negating bead colors. In the ternary model let $a$ be the first axis and $r$ a turn at cube 2. They generate $S_3$ and commute with $H$.

Read the cycle by replacing the first color with the second, the second with the third and so on. Then add the displayed shift. In this convention $w$ fixes the pattern with just a single $+1$ at place 2. Its square fixes it too. Color negation reverses this total. On the ternary model, negating the two coordinates $d,h$ fixes the five plain swaps and inverts the turn translations. It implements the [outer involution](BeadCharacters.md#why-the-two-unused-cubes-matter).

**Counting directly.** The pure six-cycle and the pair of triangles have respectively $120$ and $40$ possible permutations of those shapes. For a fixed permutation, conjugate by all 243 color translations. A fixed coloring of the pure move can advance by a constant step around each cycle, the same step for both triangles. After quotienting by overall color there are 3 such patterns on one hexagon and 9 on two triangles. So the numbers of distinct conjugates for a given permutation are $243/3=81$ and $243/9=27$. These split equally into the three fixed totals. Changes of origin of equal total differ by a zero-total shift, so each part is one class after permitting bead permutations. This gives $120\cdot27=3240$ and $40\cdot9=360$ per total. The [checker](bead_orientation.py) confirms that all other classes are stationary under the change of third cube.

The line counts and power tests give these possible ternary table columns, numbered from one.

| Bead class | Class size in $H$ | Element alone | Times $a$ | Times $r$ |
|---|---:|---:|---:|---:|
| $w,\bar w$ | 3,240 each | 30 or 31 | 30 or 31 | 28 or 29 |
| $u,\bar u$ | 360 each | 10 | 27 | 8 or 9 |

On the other 29 classes all candidate columns agree on every character used here. In particular the ambiguity between 54 and 55 is immaterial. Color negation interchanges the members of each ambiguous pair in the table, by the outer involution. It sends $r$ to its inverse, which is conjugate to $r$ in the axis group.

## Exchanging the triples

Choose the table convention in which $w$ has column 31. We show that $wa$ has column 30. Use the basis $\alpha_0,\alpha_1,\alpha_2,d,h,e,f$ of the [ternary model](Triple.md). Put

$$
x=d+h+e,\qquad y=\alpha_1-e .
$$

The vectors $u^i x,u^i y$ for $i=0,1,2$, together with $\alpha_2$, form an orthonormal basis for the quadratic form. This follows by substitution. The involution $w^3$ fixes the first triple and negates the second. Exchange $u^i x$ with $u^i y$ for all three indices. The exchange commutes with $u$ and reverses the sign of $w^3$ on $\alpha_2^\perp$. Since $w=w^3u^2$, and $w$ fixes $\alpha_2$, the exchange conjugates $w$ to $-wa$.

Each of these three exchanges is a reflection in $u^i(x-y)$, of norm 2. Their product has nonsquare spinor norm and therefore induces the outer automorphism. Projectively the minus sign disappears, proving the assertion.

One can also see the sign by counting pairs of lines. The checker counts 351 ternary lines of norm one. Reflections in norm-one and norm-two vectors fix respectively 127 and 117 of these lines. They transpose 112 and 117 pairs. The three exchanges together give an odd permutation, while all the generators of the inner group are even on these lines.

## One integer fixes the last choice

Write $\Delta=\chi_8-\chi_9$ for the difference of two ternary character rows. On columns $8,9,10,27,28,29,30,31$ the values are

$$
27,-27,0,0,3,-3,-6,6.
$$

Taking invariants under the axis group gives a virtual character of $H$,

$$
\psi(g)=\frac{\Delta(g)+3\Delta(ga)+2\Delta(gr)}6.
$$

The line counts and character table show that $\psi$ vanishes off the four classes above. It changes sign under color negation. We have $\psi(u)=\pm9$ and $\psi(w)=-2\pm1$. Therefore

$$
\langle\psi,\psi\rangle_H
=\frac{2\cdot360\cdot81+2\cdot3240\,\psi(w)^2}{58320}
=1+\frac{\psi(w)^2}{9}.
$$

This is an integer, so $\psi(w)=-3$. Hence $wr$ has column 29. Squaring gives $ur^2$ in column 9, also the column of $ur$.

Thus the two rows of choices for $w,u$ are $(31,30,29)$ and $(10,27,9)$. Changing the convention exchanges all the paired columns together, and exchanges the paired character rows at the same time. The traces on the 27 spectator multiplicity spaces are unchanged. In particular the two allocations describe the same character data under a single global relabeling.

## An independent check by multiplying classes

The first spectator axis is a reflection in class 2, as are the other two axes there. For an element in column $x$, count reflections whose product with it belongs to column $y$. The standard class-algebra formula is

$$
\frac{|J_0|}{|C_{J_0}(a)|\,|C_{J_0}(y)|}
\sum_\chi \frac{\chi(x)\chi(a)\overline{\chi(y)}}{\chi(1)}.
$$

Here $C_{J_0}(y)$ denotes the centralizer of a representative. This follows by multiplying the two class sums, which act on each irreducible by the class size times its character ratio, then using character orthogonality and dividing the total by the size of the first class. All the entries used are real integers.

| Starting column | To 28 | To 29 | To 30 | To 31 |
|---|---:|---:|---:|---:|
| 30 | 0 | 6 | 0 | 3 |
| 31 | 6 | 0 | 3 | 0 |

From 31, the only available column for $wa$ out of 30 and 31 is 30. Write $r=aa'$ with a second spectator reflection $a'$. From 30 the only available column for $wr$ out of 28 and 29 is 29. Squaring again gives column 9. The [replay](bead_orientation.txt) includes both calculations.

This settles the column ambiguity for the supported rows. The [construction on the shared groups](TwoTriangles.md#what-we-can-now-join) uses this choice. A simultaneous comparison of the full groups remains open.

Run `python3 -B bead_orientation.py /path/to/ctbllib-1.3.11.tar.gz` with the same files as the [tensor test](bead_tensor_test.py).

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
