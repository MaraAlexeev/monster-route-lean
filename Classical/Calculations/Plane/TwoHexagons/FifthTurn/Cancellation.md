# Four dots and the two orders of the switches

[Try the drawing](https://maraalexeev.github.io/monster-route-lean/#four-dot-rule) · [The construction](FromThreeStrings.md) · [Which signs are forced?](SignProof.md) · [Run the checks](#replay)

**Draw four dots.** Put two pluses and two minuses on them. Do it a second time. Multiply the signs at each dot and add. If the two divisions into pairs differ, the answer is zero.

~~~text
  First      Second       Products
   + +        + −           + −
   − −        + −           − +       total 0
~~~

Two consequences are useful. Different divisions give perpendicular vectors. And if you set aside the upper left dot, the other three contributions add to the negative of the one you set aside. This is how one route with three choices can agree with another route with only one.

**What this explains.** In the [nine-point construction](FromThreeStrings.md), two neighboring switches $V,W$ must give the same answer in either order. The former proof finished by [applying both orders to ten inputs](Forward.md#the-ten-remaining-inputs). Here we replace those comparisons with an argument using rows, columns, and the four dots. In the most interesting case, the three ways of splitting the dots are the **three lines through a point in a plane** in binary projective three-space.

This is a proposed computer-assisted proof for human review. The result about the two orders was already known for these matrices. The change is in the explanation. The proof still uses finite checks of the local coordinates, signs, and symmetries. The four dots account for the cancellations once those coordinates are available. They do not generate all the coordinates by themselves.

## Two uses of the same drawing

**One choice or three.** In the [four-color calculation](Crossed.md), the possible ways to go through a square are indexed by two bits. One value, $00$, is singled out. A row move followed by a column move may pass through that one value while the other order uses the remaining three. When this happens, the product of the two sign patterns is a nonconstant binary character. Its values are $+1,+1,-1,-1$, with a plus at $00$. Hence the three alternatives add to $-1$. The lone alternative must carry the extra minus sign. On a full square board the row and column intersect just once, which fixes the relative sign there as well.

**A missing corner.** On the [other board](Rectangles.md) put the 15 points of binary projective three-space down the side and the 15 planes across the top. Use a square only if the point lies in the plane. At an occupied square, after fixing two bits, the four labels have three possible divisions into pairs.

* A move to another plane selects the line where the two planes intersect.
* A move to another point selects the line joining the two points.

Those lines agree precisely when the other point is in the other plane. If a corner is missing, one route is impossible and the four terms on the other route cancel. If all corners exist, the same divisions appear at the endpoints, so it remains to match the signs. The [parallelogram argument](Wedge.md) lets us choose one label per corner so their binary sum is zero. Opposite sides then have the same difference, so they carry the same sign. The boundary positions require the [matching argument](Rectangles.md#where-the-boundaries-meet).

The two boards arise from different readings. In particular, the four-dot count does not assert that every path in the full space has exactly four terms.

## Why the argument covers the space

Use the [three families](FromThreeStrings.md#make-the-space) and their specified inner products. For the two points, six line bits stay unchanged. Write $k$ for the reading on these bits. In each frame the parity of a short is the parity of its first mask on the pencil at that point. The following is a disjoint count.

| Short inputs | Number | Argument |
|---|---:|---|
| Odd at both points, any $k$ | 25,600 | [Two Fourier transforms](DoublyOdd.md) |
| At least one even, nonzero $k$ | 69,888 | [Rows, columns, and four colors](Crossed.md) |
| $k=0$, eight white cards | 120 | [Two reflecting planes](EightCards.md) |
| $k=0$, one odd and one zero | 512 | [A square with a white card](Rectangles.md#a-square-with-a-white-card) |
| $k=0$, interior of the point and plane board | 1,680 | [The three lines](Wedge.md) and [cell sums](Rectangles.md#a-single-row) |
| $k=0$, boundary of that board | 480 | [Signed matchings](Rectangles.md#where-the-boundaries-meet) |
| **Total** | **98,280** | |

Eight of the former ten inputs lie in the second row. The fourth and fifth rows contain $(24,0)$ and $(16,8)$ respectively. The change of basis in each row is used only to prove equality on its indicated inputs. Some arguments also use coordinates outside that row.

The [one-braid argument](Forward.md#the-short-argument) gives the remaining 98,304 tensor and 300 symmetric directions. In brief, the kernel of $VW-WV$ is invariant under each switch. The braid with one line then supplies the even tensor vectors from the odd exchanges. The zero-reading differences supply the off-diagonal matrices. By skew-adjointness the only possible error lies on diagonal matrices, where anticommutation with $V$ rules it out. This proves commutation in all 196,884 dimensions.

## Which signs could have been different?

Keep the labels, affine action, even tensor signs, and 64-dimensional blocks fixed. Allow a separate sign for each odd exchange and for each attachment of a symmetric coordinate. Require the origin rule to respect the prescribed eightfold symmetry and to commute with its neighbor. The [geometric argument](SignProof.md) and [independent graph count](Joint.md) give one answer up to changes of basis for these 49,428 signs. The graph gives $2^{34}$ literal solutions, all related by coordinate reversals. With any one of the nine common symmetries imposed as well, only the two independent global reversals remain.

This distinguishes the [blank-card counterexample](Forward.md#a-sign-the-six-lines-cannot-choose-alone). For example, compare a white edge touching the blank with a disjoint white edge in the other frame. Their overlap is $1/8$. Reversing just one of the two attachments changes that contribution, while the reverse calculation through nonzero even blocks stays fixed.

The [earlier derivation of the 24-card movement](TwoDrawings.md) held the point formula fixed. These two uniqueness statements have different hypotheses. Neither proves simultaneous uniqueness if both sets of data are allowed to vary, or derives the full Monster from incidence alone.

## Replay

Use Python 3.10 or newer and NumPy in this directory. The scripts require assertions enabled.

~~~sh
python3 -B Cancellation.py
python3 -B Joint.py
~~~

[Local proof transcript](Cancellation.txt) · [Sign transcript](Joint.txt) · [Independent ten-input control](Forward.txt) · [Original exhaustive control](ThreeStringFull.txt)

[Cancellation.py](Cancellation.py) imports the original [switch formulas](ThreeStringAction.py), [one-point](OnePoint.py) and [line operations](ThreeStrings.py), the eight-card test from [Forward.py](Forward.py), and the local checks in [OddSquares.py](OddSquares.py), [Crossed.py](Crossed.py), [Rectangles.py](Rectangles.py), and [Wedge.py](Wedge.py). It checks the data used in the arguments, including the existence of common choices of signs for the two descriptions of a board. It does not execute the old ten final comparisons. [Joint.py](Joint.py) establishes the conditional count by connected components and basis changes. It does not need to try billions of assignments.

**What remains.** The most useful next step is to derive the changes of basis for the nonzero readings directly from the cards. In particular, the proof currently finds consistent signs on a graph for the last part of [the four-color calculation](Crossed.md). Find a formula for those signs using just the lines in an individual label, and test that formula before comparing any products. [Research plan](../NextStep.md#the-next-experiment)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
