# When the pair test gives 155 extra answers

[Coordinate recovery](RecoverCoordinates.md) · [Run the comparison](commuting_coordinates.py) · [Overview](../WhatCommutingReveals.md)

**Binary comparison and reproducible finite calculation · 12 December 2026.** This is a control for the code argument. We make no identification with the commuting graph of the Barnes–Wall orbifold.

The 24-position calculation picked the labels of smallest positive contraction rank. Then it identified pairs of positions by the shortest nonzero signatures on these labels. In the following example **both tests admit extra answers**.

## The control

Use the 32 binary five-tuples as positions. Take evaluations of polynomials of degree at most two on them, the Reed–Muller code $\mathrm{RM}(2,5)$. The 16 multilinear monomials are independent by testing vectors in order of increasing support size. Any two polynomials have even intersection, since each monomial of their product has degree at most four and even support. Thus the code is self-dual. It is doubly even since the generators have weights divisible by four and pairwise intersections even. A nonzero multilinear polynomial of degree at most $r$ in $m$ variables has weight at least $2^{m-r}$. Indeed split at the last variable. Equal halves reduce to $m-1$ variables, and otherwise their sum has degree at most $r-1$ and weight no larger than the original weight. This gives minimum distance eight, attained by a quadratic monomial.

Factor out the constants. On this 15-dimensional space use the same alternating form given by parity of triple intersection. The [script](commuting_coordinates.py) constructs the 15 matrices for contraction by a basis, adds them in every combination and row-reduces each sum. Here is the complete distribution over nonzero classes.

| Smaller weight | Rank 6 | Rank 10 | Rank 14 |
|---|---:|---:|---:|
| 8 | 620 | 0 | 0 |
| 12 | 0 | 13,888 | 0 |
| 16 | 31 | 4,340 | 13,888 |

The 31 extra labels of rank six are linear forms modulo constants. For example, restrict to the half-space where the first variable is one. Words supported there are that variable times affine-linear functions of the remaining four variables, a space of dimension five. The [restriction calculation](RecoverCoordinates.md#2-which-rows-should-we-keep) gives rank $16-2\cdot5=6$. All nonzero linear forms are equivalent by change of variables.

| Weight of signature on 651 labels | 0 | 256 | 320 | 336 |
|---|---:|---:|---:|---:|
| Count | 1 | 651 | 18,228 | 13,888 |

All 496 actual pairs are in the shortest nonzero class. The shortest-signature rule gives **155 false positives**.

## A repair using addition

The following is an exhaustive finite check for this code. Its thresholds were chosen after inspecting the geometry. It uses binary addition in the label space.

1. On the 651 low-rank labels join $x,y$ if $x+y$ also has low rank. Each vertex has 90 neighbors. Each edge has 33 common neighbors.
2. For each edge retain its two ends and the common neighbors adjacent to at least 28 of the other common neighbors. Removing duplicates gives 63 sets of 31 elements. Each set with zero added is a five-dimensional space. Each two sets intersect in one nonzero label.
3. In exactly one such set $S$, every pair of distinct members $x,y$ has an outside label adjacent to all three of $x,y,x+y$. The script checks that this identifies precisely the linear classes.
4. Remove those 31 labels and measure the signature weights again.

| Weight on 620 labels | 0 | 240 | 256 | 304 | 320 |
|---|---:|---:|---:|---:|---:|
| Count | 1 | 496 | 155 | 17,360 | 14,756 |

The pairs now have the unique minimum nonzero weight, since each pair of different positions was separated by 16 linear forms. The same decoder as at 24 positions recovers all 32 stars and every one of the 620 supports. Two pair signatures sum to another pair precisely when they share a position, by minimum distance eight. The 620 supports span the original code, checked by binary elimination.

At 24 positions no balanced word has the same contraction rank as an octad. That separation fails here. The additional calculation repairs the ambiguity in this particular example. Whether it generalizes is open in this investigation.

[Licenses and reuse](../../LICENSING.md)
