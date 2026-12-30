# Does a direction determine how its two marks move?

[One triangle and the turn](TriangleTurn.md) · [Why five drawings suffice](Erased.md) · [What remains ambiguous](OrderedMarks.md) · [Four triangles on six dots](Tests.md) · [Replay](#how-to-check-the-claims)

**The bare geometry leaves a choice. One more geometric comparison distinguishes two ways of making that choice. Even then, the individual moves have some freedom.** These are proposed classical arguments for independent review. They concern an intermediate step in constructing the Monster from [eighteen switches](../Guide.md).

## A drawing small enough to check by hand

Draw a triangle with corners H, J, and K. At the corners write 3, 1, and 1. Put a sign on each side by adding the numbers at its ends. A sum of four gives a plus, and a sum of two gives a minus.

![A triangle with corner counts 3, 1, and 1. The two sides through 3 have sign plus. The third side has sign minus.](Signs.svg)

Why do those signs matter? Each side represents a shortest direction with two marks. In one drawing, an added point lies at right angles to one mark on each side. The ordinary switches reverse zero or two choices. So the product of the three signs stays the same. If two routes give opposite products, matching the first two sides forces disagreement on the third.

The numbers come from **one set of eight coordinates**. Divide 24 coordinates into consecutive blocks of four. H, J, and K are the first three blocks. The set $e=\{1,3,4,5,10,15,19,21\}$ meets them in 3, 1, and 1 places. Each side stands for a row supported on the union of the two blocks it joins. A switch seen after the tetrahedral turn gives a factor $(-1)^{|e\cap U|/2}$ on a side with support $U$. So the three factors are $+,+,-$. [The calculation](TriangleTurn.md) derives this factor and builds the three sides from the ordinary edges between 1, 5, and 9.

## Three different questions

**1. Do the old distances and ordinary returns determine the signs?** No. In the first rule the moves carry the signs unchanged. In the second, a bilinear form over the two-element field determines the sign product on each triangle. Both agree on the original octad and pass every ordinary return. On any four prescribed drawings the full sets of added points in these two models agree after one relabeling of the old pairs. [Five drawings can tell them apart](Erased.md), even if every point label is erased. The [pentagram](Pentagram.md) gives a witness. The four-drawing claim concerns distances and whole sets of points, with no specified transport maps.

**2. What if the added points also have to fit after the tetrahedral turn?** On the example above, undoing the turn, applying the switch, and turning back as in [the proof](TriangleTurn.md) changes the product by a minus sign. Positive transport misses it. The bilinear rule gives precisely that minus sign. There is a numerical way to see the failure. For positive transport, a pair of distinct points has inner product **−1**. This violates even the lower bound of the proposed interval $[0,1/4]$. [A hand count](MinusOne.md) locates all 96 disagreements among 120 choices. The bilinear rule passes this comparison on every drawing involving only even rows.

The turn must use the same ordering of marks as the starting drawings. Requiring its images to satisfy the angle bound adds information to the ordinary return test. The comparison distinguishes these two explicit rules without assuming a classification of all possible rules.

**3. Does that fix the image of each individual mark?** No. [A change on just one partition](OrderedMarks.md) preserves every sign product on every path and every set of 256 added points. It changes the result of a particular comparison on 56 of 120 directions. Even the mark on edge 1–5 changes.

### Does the last ambiguity matter for the group?

On the marked space there is a useful distinction. Write $V$ for the ordinary switches, and suppose they are already available as operations. Replacing each generator $g$ by $g v_g$ with $v_g\in V$ gives exactly the same generated group **on this space**. One inclusion follows by multiplication. For the reverse, recover $g$ by multiplying by $v_g^{-1}$. The example with 56 changed signs has exactly this form.

This suggests a more economical target than selecting a preferred name for every mark. **Can the same correction be made simultaneously on the two remaining spaces of dimension 49,152?** On the old marked span the correction is an actual switch. On the other spaces we still have to construct its action, prove agreement with the turn, and check the relations of the eighteen named generators. Equality of generated subgroups on one space does not prove any of these statements. In particular, this work does not yet replace the [matrix witness for noncollapse](../Switches.md).

## How to check the claims

Start with the [coordinate conventions](../SixthAxis.md), [one extra point](../OneMark.md), and [the return test](../OneReturn.md). Each note identifies its additional hypotheses.

| Question | Argument and checks |
|---|---|
| Which two models are being compared? | [Explicit constructions and the distance test](Erased.md) · [Counts](erased.txt) |
| Where does the extra minus sign come from? | [One triangle](TriangleTurn.md) · [Hand count](MinusOne.md) · [All 1,120 triangle checks](TriangleTurn.txt) |
| What about different eight-dimensional spans? | [Projection and angle bounds](MixedBounds.md) |
| Can every individual mark still be recovered? | [Counterexample and freedom count](OrderedMarks.md) · [Replay output](OrderedMarks.txt) |
| How far does symmetry shorten the older 11-move comparison bound? | [Four comparisons](Tests.md) with the stronger assumptions, [13 comparisons](Thirteen.md) with weaker assumptions · [Illustrated sheet](../../../../../docs/four-triangles.pdf) |
| What can fool these tests? | [A single rule on every partition](Balanced.md) · [Five loops](prior/README.md) · [A triangle versus an angle](prior/Findings.md) |

For an independent replay, use Python 3.10 or later with assertions enabled. From this directory run `python3 -B replay.py`. It uses only the standard library. The saved [replay record](replay.txt) lists the finite calculations. The arguments about all paths and all drawings also require the proofs in the notes. No Lean verification is claimed for this work.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
