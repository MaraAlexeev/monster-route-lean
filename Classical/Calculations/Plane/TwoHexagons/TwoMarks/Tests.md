# Three drawings, or four triangles

[Back to the two marks](README.md) · [Illustrated sheet](../../../../../docs/four-triangles.pdf) · [13 readings](Thirteen.md) · [What the readings miss](OrderedMarks.md)

The same two paths work throughout. Draw the three ways to match four objects in pairs. Performing two of these matchings gives the third. In the lattice this equality needs two corrections to coordinate signs. It gives us two paths to the same place. We compare what they do to the marks.

| What we can justify about the signed moves | What suffices to decide all returns |
|---|---|
| Relabeling, independence of the distinguished block, and involutions, as specified below | **Three starting drawings, 13 triangle products in total** |
| The same hypotheses, plus invariance under the specified coordinate sign changes | **One drawing, four triangle products** |
| Only the geometry of the unmarked directions | Neither test suffices. We have explicit counterexamples. |

These are tests of consistency in the proposed marked-direction construction. The existence, finiteness, and simplicity of the Monster do not follow from the tests. We have yet to derive the signed hypotheses from the geometry. A global identity about signs can itself be expensive to check.

## The question

Use the [integer Leech coordinates](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/SixthAxis.md). Identify a shortest vector with its negative. The resulting 98,280 lines will be called rays. Each ray has two marks. A signed move transports both, possibly exchanging them.

A drawing starts with the 120 rays supported in coordinates 1 through 8, and one mark chosen on each. The allowed changes of this list are the restrictions of the ordinary switches. For a lattice vector $y$, the switch at $r$ is the bit $y\cdot r/8$ modulo two. Write $V$ for the space of these functions. Its restrictions to the starting drawing give 256 different lists of changes.

A triangle consists of three rays represented by $r,s,r-s$ of squared length 32. An ordinary switch changes zero or two signs on every triangle. Thus the product of the three signs does not depend on the choice of switch. Conversely, the [eight-bit argument](prior/Findings.md#why-one-triangle-suffices-in-the-converse) shows that these products determine the list up to a switch on the starting drawing.

**Return question.** If a sequence returns the set of 120 rays to itself, does its sign list agree with the initial one up to a switch? The [previous bound](prior/README.md) compares arrivals of lengths at most 10 and 11 on shared triangles. It does not count eleven tests. Here we replace that whole family under explicit symmetry assumptions.

## The moves and the two paths

In the extended binary Golay code, a support of size eight is an octad. Each set of four coordinates determines a sextet, a partition into six blocks of four such that any two blocks form an octad. Name a move by its distinguished block. In each block subtract half its sum from each entry. Finally, negate the distinguished block.

Read words from left to right. Put $S=1234$, $T=1256$, and $U=3456$. Let $D$ negate coordinates 9, 10, 13, 14, 17, 18, 21, and 22. Implement it by the moves distinguished by (9,10,21,22) and (13,14,17,18), in that order, in the sextet of $T$. Compare

$$
T\ U \qquad\text{and}\qquad D\ S\ D.
$$

Both paths give exactly the same coordinate transformation. Here is a way to see it. Each entry of this array is a pair of coordinate positions.

| Slot 1 | Slot 2 | Slot 3 | Slot 4 |
|---|---|---|---|
| 1,2 | 3,4 | 5,6 | 7,8 |
| 9,10 | 11,12 | 21,22 | 23,24 |
| 13,14 | 15,16 | 17,18 | 19,20 |

In each row $S,T,U$ match the slots by $(12)(34),(13)(24),(14)(23)$, respectively. On an ordinary block the reflection exchanges the two pair means and changes both their signs. It fixes the pair differences. On a distinguished block reverse these output signs. In the first row, the distinguished edges of $S,T,U$ are 12, 13, 23, respectively. The two moves $TU$ thus give $S$ on that row. In the other rows they give the matching of $S$ with positive exchanges of means and unchanged differences. Reversing slots 1 and 3 before and after $S$ does exactly this. Those reversals are $D$.

## Exactly what is assumed

Fix one lift per move for all drawings. Use a consistent reference for the same initial switch orbit. For instance, name the initial marks positive and transport signs unchanged in the reference. Let $f_s(r)$ be the sign difference from that reference on input ray $r$, written as a bit. Work modulo the ordinary switch space $V$. Equivalence modulo $V$ means a **single** switch accounts for the difference on all inputs of that move.

1. For every coordinate permutation $p$ preserving the code, $f_{p(s)}(pr)+f_s(r)$ as a function of $r$ belongs to $V$.
2. Changing the distinguished block within a sextet changes $f_s$ by a member of $V$.
3. The square discrepancy $f_s(sr)+f_s(r)$ belongs to $V$. This holds when the lifts and the reference are involutions.

These suffice for the [13 readings](Thirteen.md). They allow one common table of 15 local types. Two combinations of its entries are harmless. The 13 comparisons eliminate the others. No extra assumption about negating a four-pair octad is needed.

For the **four** readings, add invariance modulo $V$ under negating any codeword meeting each block evenly. There is a shorter formulation. Given condition 1, one identity implies both condition 2 and this extra invariance. In the sextet of $S$, take $P=(9,10,11,12)$ and $P'=(13,14,15,16)$. Require

$$
r\longmapsto f_{P}(Dr)+f_{P'}(r)\quad\text{to belong to }V.
$$

This condition concerns all rays. The [proof](OneReturn.md) and [orbit check](thirteen.txt) show why this one choice suffices. Keeping the two blocks in order, code permutations give 144 choices for the negation. Their differences span all 2,048 block-even codewords.

## The drawing with four triangles

Start both routes with $A=1239$. The full paths have lengths three and six. Draw edge 1–5 and join both ends to 2, 4, 6, and 7. Each edge $ij$ denotes the ray of $4(e_i-e_j)$. Compare the final sign products on each triangle. The drawing uses six of the 24 labels.

Under the stronger assumptions, the [normalization proof](OneReturn.md) leaves six possible bits. They are $a$ for edges inside one block, $b$ for edges crossing two blocks, $b'$ and $c$ for octad rows occupying two whole blocks with odd and even minus counts per block, $d$ for four pairs, and $e$ for a triple and five singletons. Odd rows have been normalized to zero. Condition 3 gives $b=b'$ by applying the square to a triangle of edges crossing three distinct blocks.

| Third dot | 2 | 4 | 6 | 7 | Optional 3 |
|---|---|---|---|---|---|
| Difference of products in bits | $a$ | $c$ | $d$ | $e$ | $a+b+b'$ |

The [short replay](fan.py) derives this row directly. The optional fifth triangle replaces condition 3 when actual inverses are used. The four readings are sharp for scalar triangle comparisons under these hypotheses. See [the alternate three-move return](OneReturn.md) for the lower bound and a second proof.

**Why the last bit is harmless.** The only remaining error records whether a move changes an edge into a nonedge or vice versa. It has the form $L(r)+L(sr)$, where $L$ is the nonedge indicator. The intermediate terms cancel. On the starting drawing $L$ is itself the switch given by $4(e_1+e_9)$. Transport of switches preserves switches. Every return therefore gives an allowed change. Conversely, any failed comparison gives a failed return by taking the first path and undoing the second.

## Where a false proof would enter

[The balanced rule](Balanced.md) respects every code permutation and all relations inside each sextet. It passes the four tests even on all 120 rays of the first drawing. After a different opening it fails. This control explains the need for the extra condition, and the value of the other two drawings. Two more controls [pass even the optional triangle](challenge.txt) when relabeling itself is absent. See [the ten-step witness](counter.py), [the earlier five-dot witness](prior/escape.py), and [the lower-bound argument](Bounds.md).

**Open question.** Can we derive conditions 1 and 2 directly from a rule for attaching the two marks? Start with the two permutations in [the rank calculation](four_tests.py) and a change of distinguished block. A proof for generators and a transitive set of transports would suffice. The balanced rule should survive this stage and fail the 13 tests. A derivation of the stronger reversal identity must explain why that same rule is excluded.

## Separate question about consistent rules

Crackpot's [classification proposal](ThreeMoves.md), [nine-ray square](MagicSquare.md), [five-drawing pentagram](Pentagram.md), and [shared diagonals](SharedDiagonals.md) address identification of a rule once consistency is promised. Their general proofs remain for independent review. No result above uses this classification. The square and pentagram do not certify arbitrary untested moves.

## Replay

Use Python 3.10 or later with assertions enabled. From this directory run `python3 -B replay.py`. The checks use only the standard library. [The 13-test proof](Thirteen.md) explains the small binary computation and [the independent check](independent.py) uses a separate implementation of the row action. Saved outputs accompany the scripts. The prior folder gives the earlier argument and five-dot control. This is a research packet, with finite checks of the indicated arithmetic and paper arguments for review.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
