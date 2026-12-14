# What the earlier tests ruled out

[Research guide](../Discoveries.md) · [Two states at weight two](../WeightTwo/README.md) · [Hypotheses on multiplication](../Notes/SharpSign.md)

Averaging the multiplication laws gives strikingly rigid numbers. What it costs us is the information about **which individual products have to agree**. The examples below explain why the next argument needs some of that information. These are successive AI-generated research notes for review. Read the results in the order below to distinguish initial bounds from later improvements.

## Four lessons

**1. A single missing direction would suffice for a large symmetry.** In the real 196,883-dimensional primary algebra, remove one eigenspace of multiplication by a chosen vector. Form products with at most three inputs from the remaining space and take the span. Under the specified trace laws, positive codimension forces codimension 96,256. The corresponding sign change preserves the product. Existence of a choice with positive codimension is open.

[Quadratic equation and three-input test](ThreeInputs/README.md) · [Why the product closes](ThreeInputs/ThreeInputs.md) · [Counterexample to an averaged test](ThreeInputs/SpuriousCovariance.md) · [One finite rank test](Traces/VectorTest.md) · [Review](Traces/FinalReview.md)

**2. The matrix formulation restricts how commutativity can fail.** In the symmetric-tensor formulation at order five, either all coordinate matrices commute or there is a single $a$ for which the commutators $[X_a,X_b]$ span at least seven dimensions as $b$ varies. This leaves two problems. We need the auxiliary space to exist, and we need to handle large commutator spans.

[Assumptions](Commutators/OneDirection.md) · [The circle argument](Commutators/Circle.md) · [Excluding six](Commutators/Seven.md) · [The geometric step](Commutators/HeightThree.md) · [Remaining possibilities](Commutators/README.md)

**3. Passing the averaged tests is a weak condition.** On the unit sphere of the full weight-two algebra let $M=\max (x^2,x)$. The later lower bound is $M>\sqrt{320/207}$, while $M\le4$. Attainment of four would give an Ising vector under the VOA assumptions. One proposed maximum at two is a saddle. A signed test rules out three other choices of aggregate data and their mixtures. Yet allowing all 560 block totals to vary leaves a relatively open family of dimension 430 under the stated tests. Its members are arrays of numbers. Realizing them by a common multiplication table imposes further conditions.

[Seventh trace](Traces/Seventh.md) · [Cubic bounds and controls](Cubic/README.md) · [Signed obstruction](Averages/Common.md) · [The 430 parameters](BlockTests/array/Family.md) · [Latest curvature estimate](BlockTests/peak/NearFlat.md) · [What the averages miss](BlockTests/README.md)

**4. Cancellation at a branch point needs more than the local exchange law.** An attempted proof on three-sheeted curves required a difference of two handle variations to vanish. A concrete calculation inside Moonshine with additional field insertions gives a nonzero leading term. This defeats the proposed local explanation. The vacuum comparison without additional fields remains a separate question. Keeping both ends of the handle free leads to the [genus-14 calculation](../WeightTwo/double-top/Anchor.md).

[Geometric proposal](ThreeSheets/Argument.md) · [Branch-point test](ThreeSheets/Test.md) · [The counterexample](ThreeSheets/collision/Example.md) · [Stress tensor calculation](ThreeSheets/collision/Stress.md) · [Review](ThreeSheets/CollisionReview.md)

## Checking the evidence

The [symbolic contraction](ThreeInputs/check_three.py) was checked with SymPy 1.14.0. The [second calculation](ThreeInputs/check_cancellation.py) uses just Python. The [cubic checks](Cubic/Replay.md) and [block checks](BlockTests/Replay.md) give commands and dependencies. The [three-sheet checks](ThreeSheets/collision/control.py) use exact rational arithmetic. Some exploratory scripts require optional packages or data identified in their instructions. The [weight-two download](https://maraalexeev.github.io/monster-route-lean/weight-two-checks.zip) is self-contained and covers the later chapter only.
