# Six boxes and two ways to move five

[Try the drawing](https://maraalexeev.github.io/monster-route-lean/#two-overlaps) · [Proof for one fold](Four.md) · [How the comparisons fit together](Bridge.md) · [Counterexamples](Limits.md)

**Follow-up.** [A pentagon and a swap](../Selection/README.md) give a smaller pair by movement count. [Two local agreements](../Selection/Pins.md) select the unsigned movements used below.

**Proposed classical argument for review.** In the 24-position construction, one fold acts on six blocks of four. Some operations are signed relabelings both before and after that fold. We can therefore compare two routes. Relabel and then fold, or fold and then use the corresponding new labels. Once the signed relabelings have been calibrated, **two well-chosen overlaps and the square of the fold suffice** to determine its extension to the new space, up to the stated changes of signs and coordinates. One overlap always leaves an error undetected.

## Draw it

Put four dots in each of six boxes. On the boxes the two actual moves give these cycles.

    4 → 2 → 3 → 6 → 1 → 4        leaves 5 out
    4 → 2 → 3 → 6 → 5 → 4        leaves 1 out

Imagine an error that reverses every arrow in one box. The first test misses an error in box 5. The second catches it. Since they share four boxes, agreement around both cycles forces all six signs to agree.

**Why any single comparison fails.** Its permutation preserves the six boxes. If it has several cycles, reverse one cycle and leave the rest alone. If it goes around all six boxes, alternate the signs. Shifting alternation by one place reverses every sign together, which this comparison permits. Both errors also pass the square test.

The harder direction allows **any orthogonal error on 98,304 dimensions**. The moves act inside the boxes too. Taking their fifteenth powers isolates sign changes. A [30-row calculation](Direct.py) shows that these changes and their translates span all 24 binary labels. The [proof](Four.md) uses that fact to restrict the error to two factors. The action on pairs of positions reduces the second factor to a single sign. Checking the fold twice removes a remaining possibility on the first factor. What survives is an overall sign and a change of coordinates already accounted for by a half-turn. Dropping the square check fails even with all the overlaps.

## Which signs work?

[Look inside boxes 2 and 5](Masks.md). Fix the permutations and the two switch labels. Among all 2,048 allowed choices of output signs for the second permutation, the two overlaps and square determine the fold exactly when box 2 or box 5 splits into two pluses and two minuses. In 1,920 cases the tests work. In the other 128 we construct a reflection that escapes them. [Compare two examples](https://maraalexeev.github.io/monster-route-lean/#split-box).

## How many comparisons?

The [grid](../OneDrawing/Sixteen.md) supplies the points for each comparison. A single grid comparison here means one pair of routes tested on 49,152 input points, with a partner at the second endpoint.

| After the [old ordering check](Old.md) | Grid comparisons |
|---|---:|
| Calibrate two signed relabelings in both new halves | 4 |
| Confirm the exchange of the two halves | 1 |
| Check the square and the two overlaps, each from two views | 6 |
| **Exhibit the generated construction** | **11** |

The second view has a useful picture. The first sees one half of the new space. Every unit vector in the second view projects equally onto the first half and its perpendicular complement. The views together span the space, and their signs must agree. See [the argument and the scope of each count](Bridge.md).

The eleven comparisons establish a subgroup using selected words. If the given generators are exactly the two specified relabelings, one fold, the two half-turns, and the turn, thirteen suffice for the whole action. With **10,626 independent fold lifts**, a sufficient count is 21,261 after the old check. Relabeling an already tested operation and testing an independently supplied operation are different problems. An [undetected reflection](Limits.md) explains the cost. These counts allow long words. The [earlier bound of 39](../OneDrawing/ShortReturns.md) allows many more routes.

## A separate count on the old geometry

APPD's calculation groups 8,292,375 frames into [six types and 28 ways to continue](SixFrames.md) under signed relabeling. This gives a coordinate presentation with at most 261 relations on four generators. A [fixed list of 1,631 drawings](OctadRank.md) checks each old sign discrepancy by angles. These counts concern coordinate actions and their old signs. They do not prove equivariance of an unknown extension. The direct [binary check](Old.md) used above has 72 remaining variables after elimination along a tree.

## Scope and reproduction

The old lattice geometry, the common part of the turn, and the required comparisons are still inputs. Recovering the action does not verify the eighteen named switches or establish the Monster from the six boxes. The next question is whether the two actual moves can be selected by incidence alone. See the [research plan](../NextStep.md#the-next-experiment).

Use Python 3.10 or later and the adjacent folders from this repository. Run `python3 -B replay.py` here to compare six exact computations with the saved outputs.

| Check | Transcript |
|---|---|
| [Two overlaps and a three-fold exchange](Four.py) | [Ranks and rows](Four.txt) |
| [Independent calculation with integer vectors](Direct.py) | [Cycles and 30 rows](Direct.txt) |
| [All 2,048 sign choices](Masks.py) | [Counts and line patterns](Masks.txt) |
| [Old sign equations and a single error](Signs.py) | [Rank and control](Signs.txt) |
| [Frames and continuations](SixFrames.py) | [Orbit counts](SixFrames.txt) |
| [Linear relations among 759 octads](OctadRank.py) | [88 partitions](OctadRank.txt) |

The scripts check the finite ingredients. The implications in the text are AI-generated research proposals with independent AI review. Human review remains open.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
