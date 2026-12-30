# Can the old switches absorb the ambiguity?

**Yes for the change of 56 signs.** One of the tetrahedron's half-turns already does the job. A more general ambiguity survives. We can determine the turn up to an existing half-turn by checking two return paths, provided we start with the specified signed operations. These are proposed classical arguments for review.

[Two returns and the triangle proof](TwoTests.md) · [The angle version](Angles.md) · [The two-path calculation](ExactPaths.md) · [The strongest counterexample](Strong.md) · [Replay](#reproduce-the-checks)

## The argument that fits on a drawing

Draw two marks over each direction. Write $h$ for the display half-turn that exchanges the two marks on every odd direction and leaves all the even pairs alone. For every move $s$ of one chosen partition, replace $s$ by

$$
h\quad s\quad h.
$$

A mark changes sides relative to the original move precisely when its direction changes parity. If both ends are odd, the two exchanges cancel. This is exactly the [change of 56 signs on 120 directions](../TwoMarks/OrderedMarks.md).

Keep $h$ available as an operation. The new instructions use only the old ones. Repeat the replacement to get the old instructions back, because $h^2=1$. **The two lists generate exactly the same group on all 196,884 dimensions.** This direction of the argument works in any full realization with the indicated half-turn. No matrices for the hidden directions are needed.

A named relation can still fail. Think of two routes that used to end at the same point. Change one instruction on one route and the endpoints can differ, even though both remain reachable. In the [explicit construction](ExactPaths.md), we first make the two named paths agree, including their signs on the two new spaces. After the replacement we calculate the discrepancy. Its component on the new spaces is $-E_v$ in the chosen convention. The opposite choice $+E_v$ would look identical on the original marks.

## How much of the turn can be recovered?

The original marks span 98,580 dimensions. Of these, 49,428 are common to the three drawings. A third-turn cycles the 49,152 remaining directions with two equally large new spaces. Knowing the dimensions alone gives little information about how to identify the three copies.

![If the base cannot change sign, both other sides must change together or both stay fixed.](TwoTests.svg)

In the [two-return test](TwoTests.md) the base of a triangle is an even direction, while the other two are odd. The base is fixed. A switch reverses an even number of signs, so the two odd sides must agree about whether they change. Overlapping triangles propagate this agreement to all 49,152 odd directions.

The harder step uses two specified paths to distinguish all $24\times2,048$ positions of the first new space. The fourth power of one operation reads just four places. Cycling those places distinguishes all 2,048 labels. A second comparison separates the 24 coordinate positions. The result leaves just two choices for the third-turn. The second is the first conjugated by the existing half-turn that fixes every old mark. The two choices generate the same group. **One comparison of this form cannot suffice.** Each path must be tested on a whole family of triangles. Alternatively, the [angle test](Angles.md) uses one drawing and its images under coordinate permutations and sign changes.

## Which assumptions matter?

| Starting information | What follows |
|---|---|
| Old marks and an even turn | [Two extensions](FullSpace.md) can give nonconjugate groups. |
| One switch exchanges the new spaces and switches invisible on the old marks preserve each new space | [The commutator law](HalfTurn.md) and 4,096 equal spaces of dimension 24 follow without assuming tensor matrices. |
| The bilinear rule and the chosen tensor action | [All correcting switches](SpinSwitch.md) are available from the row moves and the display. A move can still double its order. |
| One partition into six blocks with fixed-positive signs | [128 corrections](SevenBits.md) preserve every even word in that partition. Just two preserve positivity on all fixed binary labels. |
| All mirror reversals and the correct action on switch labels, even with their signs | [A rotation of two positions](Strong.md) passes these tests and still gives an infinite group. |
| Exact matrices for every turned even switch | [One sign per coordinate](SlotSigns.md) remains. [Finiteness forces a codeword](Slots.md) for these signs. |
| The prescribed tensor construction, mirror, and two geometric return tests | [The turn is unique up to an existing half-turn](TwoTests.md). This proof does not assume the exact matrices for every turned even switch as a test on the candidate. |

## What would settle more?

The two returns use **calibrated signed operations**. The cycle argument explains why they are sufficient. It gives no reason yet that the small starting geometry should supply their action on 24-dimensional spaces. The [next question](../NextStep.md#the-next-experiment) is whether that action is forced. The two-return theorem is separate from verification of the [eighteen named generators](../Guide.md), finiteness, simplicity, and identification of the Monster.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The [driver](replay.py) runs the eight calculations and compares their output with the accompanying text files. No network, precomputed Monster matrices, or external packages are required.

```sh
cd Classical/Calculations/Plane/TwoHexagons/FullSwitches
python3 -B replay.py
```

The scripts verify finite parts of the arguments. For example, [TwoTests.py](TwoTests.py) checks the rank and character separation. It does not verify the logical implication from the geometric hypotheses. The notes give those arguments. Attribution for each recorded output is the same as for its generating script.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
