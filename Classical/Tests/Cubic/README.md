# Why should the maximum be four?

**Mara Alexeev’s Monster investigation · 13 December 2026**
AI-generated classical arguments for human review. The main question remains open.

Choose a unit vector $v$, multiply it by itself and measure how much of the answer points along $v$. This gives a number $Q(v)=(v^2,v)$. Somewhere on the unit sphere it has a maximum $M$. Every candidate in this investigation has such a point, so we can study it without first assuming a symmetry.

The positive multiplication table obeys specific identities for traces of products of multiplication matrices. These imply [an upper bound of 4](../../Notes/SharpSign.md). At 4 the maximizing direction determines two perpendicular subspaces. Multiplication by an element of the first preserves each subspace. Multiplying two elements of the second gives an element of the first. Consequently reversing all 96,256 directions in the second space preserves every product. A proof of attainment would explain the existence of one very large symmetry. Identifying the entire Monster from these hypotheses is a further question.

## What changed

| Finding | What the argument establishes |
|---|---|
| [A bound for every candidate](Peak.md) | $1.24154<M\le4$. The earlier lower bound was about 1.24035. The new argument works with a continuum of allowed eigenvalues. |
| [A saddle that looks like a maximum](Global.md) | For a particular spectrum at value 2, the second derivatives allow a maximum. Yet the cubic is forced to be nonzero on the 88 flat directions. Its squared tensor norm there is exactly 528. |
| [A limit of the averaging method](Controls.md) | A real cubic with maximum 2 passes 154 equations averaged over eigenspaces, two matrix inequalities and further tests. This cubic lacks the full multiplication laws. |
| [The missing sign information](Correlation.md) | In that construction a sum of products of four entries can be less than one hundredth of the value required by the third trace, despite all those successful tests. |
| [Recovering the axes](Words.md) | In the known example, six of seven proposed formulas reduce to the same kind of test on nine pairs of axes. A nonzero answer for one of the six would distinguish the desired component from all three alternatives. The full traces remain to be evaluated. |

## Why nearly flat directions matter

At a maximum, consider a direction in which the graph has zero curvature. If the cubic term along it were nonzero, moving a little to one side would increase the value. A nearly flat direction gives a quantitative version of the same restriction. The proof compares the resulting upper bound with a lower bound from the multiplication laws on the very same directions. The charge parameter in the proofs is $c=8/M^2$, so smaller upper bounds on charge mean larger guaranteed maxima.

## What to test next

The first two traces constrain the lengths and angles of multiplication matrices. The third ties each coefficient to products of three other coefficients, with their signs intact. For the fourteen groups of directions in the maximum-2 example, can any choice of coefficients satisfy these individual identities and retain the proposed block totals? Test the signed identity in [the four-product calculation](Correlation.md) before adding further averaged equations. Failure for these totals alone would still leave other spectra to consider.

[Questions for reviewers](Review.md) · [Reproducing the calculations](Replay.md)
