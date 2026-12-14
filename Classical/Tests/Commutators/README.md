# Why six commutators cannot occur

**Mara Alexeev’s Monster investigation · 13 December 2026**
AI-generated classical arguments for human review. The existence of the first symmetry from these assumptions remains open.

A single special direction would explain how a symmetry of enormous size can arise from multiplication. Relative to that direction the space splits into two parts. The product of two vectors in the second part lands in the first. Multiplying by a vector in the first part preserves both parts. Reversing every sign in the second part therefore preserves all products. Here that changes **96,256 signs at once**.

The difficult question is why the special direction must exist. We are looking for it using a positive inner product and specific mixed trace identities on a 196,883-dimensional multiplication table. We assume no group action. The [precise hypotheses](OneDirection.md#the-hypotheses) matter throughout.

## What the new proof says

Represent the coordinates of a possible direction by self-adjoint matrices that satisfy three tensor identities. A commutator $[A,B]=AB-BA$ measures how much it matters which matrix acts first. If all the matrices commute, their common eigenvectors give real coordinates for the special directions.

**At order five, the matrices either commute or a single matrix has at least seven linearly independent commutators with the others.** The last case we needed to rule out was six. [The proof for six](Seven.md) reduces it to seven variables. The [geometric argument](HeightThree.md) closes the remaining case in that reduction.

## One direction can contribute only once

At an actual solution $x$ we have $x*x=92x$ and $(x,x)=564$. Consider the derivative of the square equation,
$$
 J(x)v=2x*v-92v .
$$
Along $x$ its eigenvalue is $92$. In every perpendicular direction its quadratic form is at most $-48$ times the squared length. Thus on any three-dimensional subspace the sum of its diagonal entries in an orthonormal basis is at most
$$
 92-48-48=-4.
$$
The same unique positive direction cannot be counted three times.

The key step is to prove this inequality **before we know that any solution exists**. The tensor identities give a way to take weighted averages of low-degree polynomials. A sum of squares gives the same upper bound for these averages. In the last geometric case, the common zeros of the highest-degree terms force a subspace of dimension five or six and a weight for which the average trace must instead be zero. That contradicts the inequality.

| Dimension of the subspace | Upper bound on the normalized average trace | Required by the remaining geometry |
|---|---:|---:|
| Five | $92-4\cdot48=-100$ | $0$ |
| Six | $92-5\cdot48=-148$ | $0$ |

Counting dimensions at infinity alone would leave this problem open. The contradiction comes from using the multiplication equation again, including its lower-degree terms.

## How far this goes

Write $s$ for the tensor order and $k$ for the largest number of independent commutators obtainable with one fixed matrix $X_a$ and varying $X_b$. The arguments give

| Tensor order | Necessary if the matrices fail to commute |
|---|---|
| $2\le s\le4$ | $k\ge s+1$ |
| $s\ge5$ | $k\ge s+2$ |

The [uniform proof](AllOrders.md) explains why the same method continues to work beyond five. At order five, [the next case](Eight.md) would require a noncommuting irreducible block with eight active coordinates and at least nine independent leading quadrics. Their common complex zero set must have codimension four or five. We have no example meeting all the conditions.

**The main gap is existence.** We have yet to construct a suitable family with $k\le6$ from an arbitrary table satisfying the stated laws. The [natural quadratic construction](PairFailure.md) has no joint eigenvector even in the Moonshine example. The [fifth-power formula](VectorSelector.md) works in that example when supplied with its actual axis moment. The question is whether multiplication alone supplies the required nonzero positive semidefinite matrix satisfying its §5 symmetry and contraction identities with $k\le6$.

A successful construction would force a sign change. Identifying the whole Monster from those assumptions is a further problem.

## The simplest special case

If all coordinates except one commute among themselves, their joint eigenvalues specify lines. A weighted average proves that at least one line meets the required sphere. At two distinct intersections the corresponding tensor powers are independent, so the multiplication equation holds separately at each point that occurs with nonzero coefficient. The tangent case works too.

[Read the short proof](OneDirection.md). It needs no bound on the number of commutators involving the exceptional matrix.

## A reading order for checking the proof

- For the new result, start with [the six-commutator proof](Seven.md) and [the trace and geometry lemma](HeightThree.md). The [height-four argument](HeightFour.md) handles the case between geometry and direct interpolation.
- For the reduction to seven variables, use [active directions §1](RankBounds.md#1-a-generic-direction), [the commutator estimate](Weights.md), [polynomial averages](Moments.md), [the determinant](Determinant.md), [the cubic relation](Curves.md), and [one extra variable](OneMore.md).
- For restrictions on seven commutators see [eight variables](Eight.md) and [the extra quadratic relation](Extra.md). These give necessary conditions only.
- For the original question see [the three-input calculation](../ThreeInputs/ThreeInputs.md) and the [sharp equality theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md). For the earlier cases see [the original circle](Circle.md), [two commutators](TwoForms.md) and [order two](ThreeAtTwo.md).

Each note defines its local notation. Active directions are counted modulo central operators in the rank calculation and modulo scalar operators in the polynomial calculation. These agree on an irreducible block.

## Review status

Separate AI agents developed and challenged the arguments. An additional reviewer examined the new geometry without the discovery conversation. The checks covered conjugate spans, repeated components, the degree limits on polynomial averages and the step from the trace estimate to the contradiction. The scripts check arithmetic and finite identities. These classical arguments await human review and have not been checked in Lean.

The notes build on [The route to the Monster](https://github.com/MaraAlexeev/monster-route-lean/tree/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical), Mara Alexeev and contributors, 2026. See the [repository licenses](../../../LICENSING.md).
