# Does multiplication force a third solution?

**Research note for review · 13 December 2026**

**The existence question remains open.** The strongest new result is a short test for one kind of symmetry. Start from an arbitrary direction, remove one eigenspace of multiplication by it, and form all products of at most three remaining inputs. If the resulting span misses even one direction, then it misses exactly 96,256. Reversing those 96,256 directions preserves every product.

## Why this would be a symmetry

On the 196,883-dimensional space perpendicular to the energy vector, write $x*y$ for the projected product. We assume the [positive metric and specific trace laws](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) studied in this project. Picking a splitting in advance generally changes the table when signs are reversed. A successful splitting has an exact rule. Two reversed inputs multiply into the fixed space, one reversed input gives a reversed output, and two fixed inputs give a fixed output. That rule explains why the sign change works.

The [original equation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/ThirdSolution.md) asks for a symmetric matrix $Q$ satisfying

$$
 Q(x*y)=Q((Qx)*y+x*(Qy)).
$$

Set $H=I-2Q$. Pair the equation with $z$, write its two cyclic permutations, add two of the three equations and subtract the third. The result is just

$$
 (Hx)*(Hy)=H(x*y).
$$

This reversible change of equations identifies the two constant solutions immediately. The identity map and the zero map preserve multiplication. They correspond to $Q=0$ and $Q=I/2$. Every other symmetric solution is a genuine sign change. Indeed its kernel is an ideal, and the [trace calculation](GrassmannSigns.md) rules out any nonzero proper ideal. So a nonzero $H$ is invertible. The second trace makes it orthogonal and symmetry gives $H^2=I$.

## What to check first

1. **[Three inputs suffice for the Ising test](ThreeInputs.md).** The striking step is that four different fifth traces contain four unknown quantities, but their coefficient rows are dependent. Eliminating them leaves a polynomial with only two possible real nonzero roots. The result removes the old assumption that the starting direction is stationary. An [alternative proof](TwoRounds.md) uses a larger span. [One attempted shortcut](OneRoundControl.md) loses an essential equation.
2. **[A test allowing a six percent range](NearFixed.md).** A simpler matrix equation averages the multiplication constraints. If a real symmetric solution has all its singular values between 0.94 and 1.06, then it preserves multiplication exactly. This gives another target for an existence argument.
3. **[Which subspaces actually count?](GrassmannSigns.md)** A projective formulation excludes extraneous complex planes. It leads to a finite, very large [degree bound for the original equations](AffineCutoff.md). No calculation at that bound was attempted.
4. **[Why low-degree checks can mislead](SpuriousCovariance.md).** A positivity test accepts rank 98,000 when the squares of the reversed basis vectors sum to zero, even though the required multiplicities would be fractional. [Through degree three](CubicDegree.md), subject to the earlier diagram comparisons, all affine-linear coordinates survive. [A separate example](Control.md) has the first two traces and a strong inequality excluding extraneous complex planes, yet it has only the two constant solutions. It violates the fourth trace.

## The question left for an existence proof

Can the full trace identities force a choice of $u,x$ for which $D_3$ is proper? Equivalently for this particular route, can the [degree-six matrix](ThreeInputs.md#a-single-matrix-to-test) lose rank anywhere? Failure of that route would still leave other types of signs possible. A single sign supplies one involution. A further argument would be needed to identify the whole symmetry group as the Monster.

These are AI-generated classical arguments. Independent agents checked the central cancellations and tried to construct counterexamples. The arithmetic tests check the formulas. Existence remains open. The results are separate from the earlier Lean theorem.
