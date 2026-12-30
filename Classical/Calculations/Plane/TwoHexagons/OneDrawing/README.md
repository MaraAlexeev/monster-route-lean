# One mark, sixteen lines

[Try the eight-by-eight grid](https://maraalexeev.github.io/monster-route-lean/#one-drawing) · [Precise theorem](ShortReturns.md) · [Grid proof](Sixteen.md) · [Three folds by hand](ThreeFolds.md) · [Next experiment](../NextStep.md#the-next-experiment)

**A proposed classical argument for review.** To check whether the prescribed pairs of marks return correctly after arbitrarily long paths, it suffices to compare certain images of one starting mark. Each route to an image uses at most **39 ordinary moves and two third-turns**. This replaces the unrestricted paths in [the previous result](../Slots24/README.md). It bounds the length of the routes. There are still many of them.

## The picture

Suppose an orthogonal motion carries each of 49,152 perpendicular unit vectors to itself or its negative. Each sign could vary independently. But if two vectors have nonzero inner product and each comes back up to sign, their signs must agree. Can we connect all 49,152 this way using the points already available?

Draw an eight-by-eight board. Put six dots in each square. Each dot represents two groups of 64 perpendicular directions, accounting for $8\cdot8\cdot6\cdot2\cdot64=49{,}152$ directions.

| One added point for each line | 1 | 2 | 3 | 4 | 5 | 6 |
|---|:---:|:---:|:---:|:---:|:---:|:---:|
| Row | ● | ● | | | ● | ● |
| Column | | ● | ● | ● | ● | |

One row point has nonzero inner product with **every** basis vector under its four dots along that row. A column point does the same for its four. At a crossing they share dots 2 and 5. Every row crosses every column, so one sign determines the rest. [The actual 24-place drawing](Sixteen.md) supplies exactly these overlaps. It uses three copies of one partition related by a single cycle.

Sixteen added points are necessary if we retain this tiling. We can then remove one original basis vector per line, keeping 49,152 tests in all. The [reflection counterexample](Sixteen.md#sharp-even-for-all-two-turn-returns) explains why fewer fixed inputs fail for the old two-turn test, even if one checks every word of that form. Different tests might need fewer points.

## How this controls long paths

1. **Compare arrivals on the same 120 rays.** Choose a short route to each drawing and check its extension by one move against the chosen arrival. The angle condition forces the arriving point into the correct set of 256 points.
2. **Compare two routes that agree on the common space.** On the grid, each test point has a partner. The two inner products add to two. Requiring them to lie in $[0,1/4]$ for distinct points forces an exact match with one partner. The sixteen lines then force one sign for the whole space.
3. **Insert the chosen short routes along any long path.** Each successive comparison contributes just a sign. Intermediate routes cancel with their inverses. This is how a bound on individual tests controls arbitrary paths.

The [proof](ShortReturns.md) specifies the routes and verifies that the reference model passes. The angle condition is imposed only on the stated pairs. A bound on the entire orbit is unnecessary.

## Where 39 comes from

| What to do | Upper bound on ordinary moves |
|---|---:|
| Bring a coordinate frame home, counting all folds | [4](FrameRadius.md) |
| Remove the remaining signed permutation | [9](Monomial.md) |
| Correct the order of the old pairs by a switch | [10](FrameRadius.md#two-half-turns-suffice-for-every-old-sign-correction) |
| Reach any required old action after the first test | 23 |
| [Prepare a grid point](Preparation.md) after the first turn | 15 |
| Prepare its partner instead | 16 |

One route costs at most $15+23+1$ and the other at most $16+23$. The initial turn and one further turn are counted separately. The numbers are upper bounds. If legal coordinate sign changes are allowed between folds, the first line has an elementary [three-fold proof](ThreeFolds.md), and two do not suffice.

## A separate bound on the number of comparisons

[Two cycles on six boxes](../Overlap/README.md) give a way to use fewer routes at the cost of allowing longer words. That argument distinguishes the generated subgroup from a list of independently supplied motions.

## What remains open

The 24-coordinate geometry, the display rotations on the common part, and the comparison rule are hypotheses. A single mark generates the test points, but the drawing alone has not yet been shown to force the angle condition. The conclusion recovers the action up to the [specified changes of coordinates](../Slots24/Partners.md#5-the-remaining-sign-in-the-first-factor). The individual eighteen switches and their relations still require a separate argument. This is not a proof of the existence or simplicity of the Monster from a grid.

## Reproduce the checks

Run `python3 -B replay.py` in this directory with Python 3.10 or later. The scripts use the standard library and neighboring files in the checkout. The [driver](replay.py) compares all five outputs with the saved transcripts.

| Calculation | Record |
|---|---|
| [Grid, crossings, and basis exchange](Sixteen.py) | [Grid transcript](Sixteen.txt) |
| [The 64 sign patterns](Opening.py) | [All 2,016 cross products](Opening.txt) |
| [Distances on frame labels and switch corrections](FrameRadius.py) | [Orbit counts](FrameRadius.txt) |
| [Signed permutations in nine folds](Monomial.py) | [Class certificates](Monomial.txt) |
| [Independent calculation with the overall coordinate sign retained](nine.md) · [Script](nine.py) | [Exact signs](nine.txt) |

The checks cover finite parts of the proof. The general implication for every path is a mathematical argument submitted for human review. No formal verification or novelty claim is made here.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
