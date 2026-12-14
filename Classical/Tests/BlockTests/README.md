# What the multiplication laws determine

**Monster investigation · 13 December 2026**
Classical research notes prepared by AI agents for independent human review. The main question remains open.

Take a unit vector $v$, multiply it by itself, and measure the component along $v$. How large can $(v^2,v)$ get? Our [earlier argument](../../Notes/SharpSign.md) gives an upper bound of four. If some direction attains four, the multiplication table has a symmetry that reverses exactly 96,256 dimensions. Why should any direction attain it?

## What we learned

**The full multiplication laws are much more rigid than the averages we have been testing.** For one proposed spectrum at a maximum of two, the averaged tests allow 430 independent parameters to vary. By the project's earlier rigidity estimate, at most finitely many choices could come from a table satisfying the full trace laws. There might be none.

A short example explains the difference. Take five equally spaced groups of directions and change the totals of squared products using the coefficients $1,-4,6,-4,1$. These changes cancel in every average weighted by a constant, a linear function, a quadratic or a cubic. The same cancellation works in several slots of the multiplication table. [The five-block argument](array/Rigidity.md) shows exactly what information is lost.

**There is also a new bound that applies to every allowed spectrum.** At a maximum the graph of $(v^2,v)$ bends downward in each transverse direction or is flat. The less it bends in three given directions, the smaller their joint cubic coefficient must be. [The new estimate](peak/NearFlat.md) uses the sum of the three curvature deficits. It improves the guaranteed lower bound from roughly 1.24154 to
$$
 M>\sqrt{320/207}\approx1.24334,\qquad M\le4 .
$$
The numerical gain is small. The useful part is an inequality on individual products and arbitrary subspaces.

## How the tests performed

| Test | Outcome |
|---|---|
| [First weighted comparison](../Averages/Common.md) | Excluded all three earlier sets of totals and their convex mixtures. |
| [Intermediate products](path/Paths.md) | Two replacements passed the commutator tests. Tracking intermediate products excluded the entire line segment between them. |
| [All 560 totals free](array/Family.md) | Two new exact examples pass the expanded tests. The admissible numerical data include a relatively open set with 430 parameters. |
| [One simultaneous assignment](array/Shared.md) | Both examples admit the proposed shared inner products. Each passed 1,125 signed equalities and 240 positivity checks. [Independent review](review/Shared.md) also gives positive diagonal matrices for the unsigned data. |
| [Maximality on this spectrum](review/Plane.md) | The new curvature bound is useful in general. On these fourteen levels the averaged pair test already follows from earlier inequalities. |

The examples each admit a real cubic with maximum two under the weaker conditions. The auxiliary numbers can also be chosen consistently. We have **no construction of a single cubic satisfying the full laws** with those data. In particular, this work gives no counterexample to the proposed maximum of four.

## The next question

Can the same multiplication matrices simultaneously produce the individual coefficients, their signs, and all the intermediate products? In a full solution every coefficient must satisfy
$$
 899(F_u v,w)=\operatorname{tr}(F_uF_vF_w).
$$
This relation uses the very same multiplication matrices on both sides. The next experiment should impose that requirement directly on a common set of vectors. A useful first target would be to rule out a whole neighborhood of the surviving data, or give a construction that satisfies this relation together with the exact slice inner products.

[Reproduction guide](Replay.md) · [Two energy insertions](path/double.md)
