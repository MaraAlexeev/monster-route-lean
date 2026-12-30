# Two pentagons on six tetrahedra

[Single-fold calculation](../Overlap/Four.md) · [Check](Pins.py) · [Output](Pins.txt)

A **marking** chooses one vertex on each of six tetrahedra. Take as many markings as possible, subject to one rule. Two different markings may agree on at most two tetrahedra. There are at most $4^3=64$, by reading any three. The bound is attained. In every such maximum family, **any three marks determine all six**, and the family is unique up to naming the vertices. A proof is below.

Draw two oriented pentagons with a common path.

$$
\begin{array}{rcccccccccc}
C:&4&\to&2&\to&3&\to&6&\to&1&\to 4\\
D:&4&\to&2&\to&3&\to&6&\to&5&\to 4
\end{array}
$$

Each arrow carries four vertices to four vertices. Each move also acts inside the tetrahedron its pentagon omits. Require both permutations of the 24 vertices to preserve the family of markings.

**Rule.** Start on tetrahedron 2. Going once around either pentagon fixes one vertex there and cycles the other three. Call the fixed vertex the pin of that pentagon.

* The two pins differ.
* On the first shared arrow $4\to2$, both moves agree on every vertex.
* On the next arrow $2\to3$, both moves agree on the pin of $D$.

**Result.** There is exactly one ordered pair of moves up to a common relabeling preserving the markings and each tetrahedron. It gives the unsigned permutations of $ba$ and $b^2a$ in [the two probes](../Overlap/Four.md#pack-all-four-into-two). No permutation words are needed to define the pair.

The decisive observation is that the pin of $D$ on 2 determines its pins on 4 and 3 by following $C$ backward and forward. Those are three marks. The remaining marks are forced.

## What the marking rule supplies

Use the four symbols $0,1,w,w^2$, with $w^2=w+1$ in the field of four elements. Use the six columns

$$
(x,\ y,\ z,\ x+y+z,\ x+wy+w^2z,\ x+w^2y+wz).
$$

Call this family $H$. Any three columns determine $x,y,z$, by elimination. This proves the bound is attained. It is the classical hexacode.

Here is a uniqueness proof that does not assume linearity. Give the four vertices of each tetrahedron names in the two-dimensional binary vector space. Every permutation of four symbols is affine, since there are $4\cdot6=24$ invertible affine maps. Use the first three tetrahedra as inputs. In any output column fix one input. We obtain a Latin square on the other two, with an orthogonal Latin square from another output column.

Every Latin square on four symbols with an orthogonal mate is the addition table of the binary two-space up to independent renamings. To see this, make its first row the identity. Each other row is a derangement. If one is a four-cycle, rename to make the first two rows $0123$ and $1230$. The last two rows must be $2301$ and $3012$ in some order, since the remaining entries in each column force the next choice. This is cyclic addition modulo four. It has no transversal, since the sum of the four selected symbols would be both $2$ and $2+2=0$ modulo four. An orthogonal mate would supply a transversal. Thus all three derangements are double swaps, giving the binary addition table.

Consequently each two-input slice of every output is affine. All mixed differences vanish, so each output is a sum of three one-variable maps and a constant. Each one-variable map is affine. Move one marking to zero and choose names so that column 4 is $x+y+z$. Normalize the coefficient of $x$ in columns 5 and 6 to the identity. In column 5 the other two coefficients are invertible binary maps distinct from the identity and each other, with each pairwise difference invertible. This follows by solving for two unknown inputs from columns 4 and 5. The only possibilities are the two three-cycles on the nonzero symbols, multiplication by $w$ and $w^2$. Choose the common names so they occur in that order. Column 6 must reverse them by the same solvability condition. This proves the claimed normal form.

## Why the two moves are forced

Any symmetry fixing each tetrahedron is a translation by a marking followed by a common multiplication by $1,w$, or $w^2$. Indeed after removing a translation, preserving column 4 forces the first four linear maps equal. Column 5 forces that common map to commute with multiplication by $w$, and both remaining maps must agree with it. Conversely all these changes preserve $H$.

For each box cycle, one lift fixing the zero marking is given below. In each source column multiply by its displayed coefficient, then move to the destination column. Direct substitution in $H$ verifies the table.

| Source tetrahedron | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Destination under $C$ | 4 | 3 | 6 | 2 | 5 | 1 |
| Multiplier $U$ | $1$ | $w$ | $1$ | $w^2$ | $w^2$ | $w$ |
| Destination under $D$ | 1 | 3 | 6 | 2 | 4 | 5 |
| Multiplier $V$ | $w$ | $1$ | $w$ | $w^2$ | $1$ | $w^2$ |

All alternatives allow one common scalar per row and an output translation by a marking. In fact agreement on just two distinct vertices of the first shared arrow implies agreement on all four, since two affine maps of one field variable are equal if they agree at two inputs. Agreement on $4\to2$ forces the two scalars to be the same, say $k$. The linear parts of the fifth powers are $k^5w$ and $k^5 w^2$, respectively, on every tetrahedron. If $k\ne1$, one of these is the identity, so the return there is a translation and cannot fix exactly one vertex. Therefore $k=1$.

Each fifth power has a unique fixed marking, since multiplication by $w$ or $w^2$ followed by addition has a unique fixed point in $H$. The original move must fix this marking too. Its entries are the six fixed vertices of that fifth power. The move is therefore the displayed linear map centered at this marking.

Translate the first fixed marking to zero. Write $y$ for the second. The pin on tetrahedron 2 differs from zero, so by common scaling arrange $y_2=w^2$. The shared first arrow gives $y_2=w^2y_4$, and agreement at the second pin gives $y_3=wy_2$. The three determined entries $y_4,y_2,y_3$ force

$$
y=(w^2,w^2,1,1,1,w^2).
$$

Conversely use $C=U$ and $D(t)=y+V(t+y)$, where $U,V$ include the displayed movement of columns. They meet every requirement. The initial arrow agrees everywhere because its linear parts agree and it agrees at $y_4$. This proves existence and uniqueness.

## Comparison with the numbered drawing

In the Golay construction take each codeword meeting the six tetrahedra oddly. Mark the minority vertex in each block, either the single included vertex or the single excluded vertex. There are 2,048 odd codewords. A marking determines its word up to complementing an even number of whole blocks, giving $2,048/32=64$ markings. Two different markings cannot agree in three places by the [three-box argument](../Overlap/Masks.md#four-possible-lines-in-each-box) applied to the difference of the two codewords.

For any one of these markings a set with the prescribed minority vertices is legal exactly when the number of three-element blocks is odd, because its weight $6+2j$ must be divisible by four. All 32 such choices occur. Hence the marking family recovers the set of odd codewords, which spans the full code by taking differences. Preserving the family and preserving the code are equivalent here.

The following names identify the normalized construction with the two unsigned moves in the numbered drawing.

| Box | $0$ | $1$ | $w$ | $w^2$ |
|---|---:|---:|---:|---:|
| 1 | 4 | 2 | 1 | 3 |
| 2 | 6 | 5 | 7 | 8 |
| 3 | 12 | 9 | 11 | 10 |
| 4 | 14 | 16 | 13 | 15 |
| 5 | 20 | 19 | 18 | 17 |
| 6 | 22 | 24 | 23 | 21 |

For example, the first shared edge takes $13,14,15,16$ to $5,6,7,8$ in that order. The two pins in box 2 are 6 and 8. Both moves take 8 to 9.

## How much freedom was removed?

There are 192 choices over either box cycle. The [replay](Pins.py) classifies all $192^2$ ordered pairs up to simultaneous conjugation by the 192 changes fixing the boxes. It finds 198 classes, grouped by orders.

| First order / second order | 5 | 10 | 15 |
|---|---:|---:|---:|
| 5 | 2 | 4 | 12 |
| 10 | 4 | 12 | 32 |
| 15 | 12 | 32 | 88 |

Here is also a count by hand. For each of the nine pairs of linear parts $A,B$, translations of the origin change the two constant terms by $((1-A)t,(1-B)t)$ for $t\in H$. This map is injective. A shared fixed vector would require both linear parts to have order five, so $A=wU$ and $B=w^2V$. On the first shared leg their multipliers differ. Thus the vector is zero on 4 and 2, hence on 3, which forces it to vanish. The quotient of the two constants therefore has dimension three over the four-element field. Common scaling leaves 22 possibilities, zero and 21 lines. This gives $9\cdot22=198$.

If a linear part has order five, its fixed subspace is one-dimensional. Along the moving cycle one value determines the other four, and the remaining one is determined by the marking rule. A nonzero fixed vector exists because the omitted column is unchanged and summing five iterates preserves that column. The affine map has order five precisely when its constant lies in the image of one minus the linear part, a single linear condition. Otherwise the fifth power is a nonzero translation, giving order ten. The two conditions when both apply are independent since they involve separate constants. Counting zero and the lines in these subspaces gives the table.

Among the 88 classes with both orders 15, **84** already have the two required pair orbits, the 36 pairs inside boxes and the 240 across boxes. Thus these transitivity and order tests do not select the pair.

To see the 84 directly, if the two centers agree, their six vertices form an invariant subset. This excludes four classes, one per pair of linear parts. Otherwise the commutator of the two fifth powers is a nonzero translation. Indeed these powers are scalar rotations about different centers, so reversing their order changes their constant term by the difference of the centers times two nonzero factors.

The translations they generate by conjugation form a subspace over the four-element field because the first fifth power acts by a nontrivial scalar on translations. This subspace is invariant under both $wU$ and $w^2V$. There is no common invariant line, since an order-five operator acts trivially on an invariant line and we ruled out a shared fixed vector. There is no common invariant plane either. The plane of markings zero on the omitted tetrahedron is invariant for each respective order-five operator, and the two planes differ. If either operator had two such invariant planes, their intersection would be a fixed line contained in its zero plane. This is impossible because a nonzero fixed marking has nonzero omitted coordinate. Thus the subspace is all of $H$.

The two pentagons act doubly transitively on the boxes, since they act transitively and the first fixes one box while cycling the rest. Translations can prescribe two entries independently, giving transitivity on pairs across boxes. Within a box the scalar action cycles the three possible nonzero differences, and translations again suffice to move the starting vertex.

Agreement on the first shared leg leaves six classes. Distinct pins leave four. Agreement at the second pin leaves one. Dropping each of these last three conditions separately leaves 16, 2, and 4 classes, respectively, with the two orders retained.

The calculation uses standard Python 3.10 or later with assertions enabled and the neighboring Overlap folder. The [transcript](Pins.txt) includes an explicit comparison with the numbered example.

**Scope.** The maximum marking rule and the two local comparisons are assumptions. Six independent tetrahedra by themselves impose no such coupling. This selects the unsigned permutations. The [shorter pentagon and swap](README.md) use a different pair. The result here does not force [the signs](../Overlap/Masks.md), the switch labels, or the existence of the larger group.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
