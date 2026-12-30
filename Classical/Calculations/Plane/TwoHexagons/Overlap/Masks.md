# Look inside boxes 2 and 5

[Six-box drawing](https://maraalexeev.github.io/monster-route-lean/#two-overlaps) · [Base proof](Four.md) · [Calculation](Masks.py) · [All counts](Masks.txt)

Keep the permutations and the two switch labels in [the single-fold proof](Four.md). Vary the sign change after the second permutation $b_0$. Write $a$ for the first permutation and $b=R_E b_0$, where $R_E$ negates the positions in $E$. Allow any Golay word $E$ meeting each box evenly. Number the boxes in order, starting with positions 1 through 4. We say a box is **split** if it has two pluses and two minuses.

**Criterion for this family.** Use the two overlaps constructed from $ba,b^2a$ and the square of the fold. They determine the fold up to the ambiguities in [the theorem](Four.md) if and only if **box 2 or box 5 is split**. Look at positions 5 through 8 and 17 through 20 of $E$. The criterion concerns the output signs in the definition of $b$, before the products are taken.

All 2,048 choices give exactly the same cycles on the six boxes. Counting each codeword separately, 1,920 work and 128 admit an extra reflection. Among the choices of eight minus signs the counts are 336 and 39. Opposite sign lists are both counted.

## What is computed

For every mask, the [replay](Masks.py) checks the following using integer permutations and 24-bit linear algebra.

* Both $c_1=ba$ and $c_2=b^2a$ have order 15 **modulo overall sign**. The fifteenth power can be $-I$. These signed permutations preserve the six-box partition and their folds back are monomial, since the mask meets each box evenly and hence fixes the second frame label.
* The two averaged switch labels of [the two-probe construction](Four.md#pack-all-four-into-two) span the full 24-space under $a,b$. Their action on labels is unchanged by an overall coordinate sign. The common fixed space on labels is $\langle m,sm\rangle$.
* The underlying permutations stay fixed. They are transitive on the 36 pairs within boxes and the 240 pairs across boxes.

For clarity about the first point, a lift $L_i$ has $L_i^{15}$ equal to a switch up to the central sign, since its coordinate action is projectively trivial. Thus $L_i^{16}$ has the required projective coordinates and scalar fifteenth power on the new space. The packed-probe argument still gives the error $P_y\otimes D$, with $y$ fixed by both permutations and $D$ commuting with both signed matrices $c_i$ up to sign. In fact the latter commutations are exact. If $Dc_iD^{-1}=-c_i$, raising to the fifteenth power contradicts $c_i^{15}=\pm I$. Thus $D$ commutes exactly with $b=c_2c_1^{-1}$ and $a=b^{-1}c_1$. This also handles sign changes with trace zero.

The following argument explains the split test. Its final step from the tests to the full space still uses the rank checks above.

## Four possible lines in each box

In each box identify opposite sign lists. The even lists give four lines. Use the following letters.

| Line | Representative | Negative positions within the box |
|---|---|---|
| 0 | $++++$ | none |
| A | $--++$ | 1 and 2 |
| B | $-+-+$ | 1 and 3 |
| C | $+--+$ | 2 and 3 |

Multiply signs to add letters. For instance $A+B=C$. Every line is an eigenline of the fold on the block. The all-ones vector is perpendicular to the other three, each of which has sum zero.

**Three boxes determine the six letters.** The six block parities of a codeword agree because the union of any two boxes is an octad. Their common bit is nonconstant by the dual minimum weight eight, leaving $2^{11}$ even masks. Flipping an even number of whole boxes is allowed and gives 32 changes leaving the letters fixed. These are all such changes because a union of an odd number of boxes would give a single box after removing pairs, violating minimum weight eight. So there are 64 six-letter lists.

If three letters are zero, the other three must be zero too. Otherwise clear every all-minus box by whole-box flips, using one split box to correct the parity of the number of flips if needed. A nonempty codeword of weight at most six would remain. Hence projection to any three boxes is injective, and by counting it is bijective. In particular boxes 1, 2, and 5 can carry any three letters. This is the source of the fraction $1/16$ once we know that failure requires zeros in boxes 2 and 5.

## How to see the separating sign

If box 2 splits, use $b^3$. The underlying permutation $b_0$ has order three and fixes the four positions in box 2 individually. Thus the pure sign change $b^3$ splits that box.

If box 2 does not split, use $w=(b a b a^2)^3$, reading rightmost first. Its permutation is the identity. We only need its first box. Here are the four basis cases for the remaining letters on boxes 1 and 5. The table records actual sets of negative positions for checking by hand.

| Box 1 | Box 5 | Mask $E$ | Six letters of $E$ | Box 1 of $w$ |
|---|---|---|---|---|
| A | 0 | 3, 4, 10, 11, 13, 14, 21, 23 | A 0 C A 0 B | 0 |
| B | 0 | 1, 3, 9, 10, 14, 15, 22, 23 | B 0 A C 0 C | 0 |
| 0 | A | 9, 10, 13, 14, 17, 18, 21, 22 | 0 0 A A A A | C |
| 0 | B | 10, 12, 14, 15, 17, 19, 21, 23 | 0 0 B C B B | A |

For a direct check apply these two permutations by sending position $i$ to entry $i$ of the corresponding row, flipping the sign after each $b_0$ when its destination lies in $E$.

    a     19 17 18 20   12 10 11  9   22 24 23 21    5  6  7  8    3  2  4  1   13 16 15 14
    b₀    20 19 18 17    5  6  7  8    9 12 10 11    2  1  3  4   16 15 13 14   22 24 23 21

The sign accumulated along each path is linear in the mask bits. Flipping entire boxes changes only entire boxes in the result. The table therefore proves that, with box 2 unsplit, a split in box 5 always splits box 1 of $w$.

A pure sign change splitting one box distinguishes a pair within that box and a pair between boxes. By the two pair orbits its conjugates distinguish every pair of positions. Therefore $D$ is diagonal. Exact commutation and transitivity force $D$ to be scalar. The [square test](Four.md) finishes the proof.

## The error if both tests on boxes fail

If boxes 2 and 5 are unsplit, only the first two basis rows above are needed. Choose a line in each box by the following table.

| Mask letters | Six lines |
|---|---|
| A 0 C A 0 B | 0 A B A 0 C |
| B 0 A C 0 C | 0 C C C 0 A |

In each row, $a$ and the signed $b$ carry each line to the chosen line in its destination box. This follows by applying the displayed permutations to the four signs, with the indicated flips for $b$. Add the rows for the third nonzero case. Use six all-ones lines for the zero case. These operations work because transporting a line by $b$ permutes its signs and adds the mask at the destination. Whole-box flips have no effect on lines.

Let $D$ negate the six chosen lines and fix their orthogonal complement. It commutes with both signed permutations and with the fold, and $D^2=I$. Take the candidate fold equal to $S(I\otimes D)$ on the new space and keep its old action unchanged. It passes the square and both conjugation comparisons. Its non-scalar second factor excludes both permitted answers. This constructs an actual error for every failing mask.

The rank computation and the four-row argument concern this specific choice of permutations and switch labels. They leave open why these permutations, or an equivalent pair, should arise from the original geometry.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
