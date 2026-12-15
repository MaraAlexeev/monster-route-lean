# A positive 24-plane passes every second-order test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation for review, December 15. This concerns the actual Griess algebra. The objective $D$ is the sum of the unordered pairwise Norton gaps on a primary cubic-zero 24-plane, as in [Frame](Frame.md). The global minimum in this example is zero.

**Claim.** There is a stationary plane with $D=24$ where the Hessian is nonnegative on the **entire linearized tangent space**, including directions which might fail higher compatibility. The transverse part away from the 300 matrices is even positive definite. Thus the multiplier and second-order tests alone cannot show every positive-energy stationary plane has a descent. There is still a path at constant cost followed by descent after rotation. Neither actual local minimality nor higher-order descent at the given orientation is proved.

## The plane and the quadratic form

Choose the 24 coordinate directions along a shortest-vector frame, as in [MixedSplit](MixedSplit.md). For each edge $i$ of the 24-cycle take $E_i$ to be the symmetric matrix supported on the two off-diagonal entries of that edge, both one. The product is the anticommutator, and $(A,B)=\operatorname{tr}(AB)/2$. The absence of triangles makes the cubic zero. Each edge contributes gap one with its two neighbors and zero with other edges. The gap operator $K=\sum_i(L_{E_i^2}-L_{E_i}^2)$ satisfies $K E_i=2E_i$, so the plane is stationary even before imposing the cubic. In particular take zero cubic multipliers.

A rotation of the frame inside its span contributes nothing to the Hessian, including its mixed terms at a stationary plane. Take velocities $Y_i$ perpendicular to the frame, put $A_i=L_{E_i}$, and use the coefficient of squared time
$$
 Q=\sum_i ((K-2I)Y_i,Y_i)+2\|\sum_i A_iY_i\|^2
    -\sum_{ij}(A_iY_j,A_jY_i)-\sum_{ij}(E_i E_j,Y_iY_j).
$$
This follows by expanding the gap on the orthonormalization of $E_i+tY_i$. The expression splits over the orthogonal summands of the matrix action because every $E_iE_j$ is a matrix. The linearized cubic constraints only see matrix components.

## The matrix part

Coordinate sign changes multiplied by the corresponding row signs fix the list. Decompose variations by the sign character. For a chord in the slot of an edge, the character is their symmetric difference as sets of vertices. A diagonal in an edge slot has the character of that edge. There are only the following cases. The claims below also have a [direct exact check](cycle_index.py).

1. **Two nonadjacent vertices.** The two vertices exchanged are $a,b$. Each variable replaces a cycle edge incident with $a$ by the chord with $b$ substituted for $a$, or conversely. The chord must be outside the frame. The matrix of $Q$ has all entries one, hence is positive semidefinite. To check this, the diagonal is the change in total incident gaps, three minus two. For different variables, the two products in the positive square are both the $ab$ edge. The sum of the two crossed pairings subtracted in the formula is one.
2. **Four vertices.** A variable replaces one edge internal to that four-set by its complementary pair, which cannot be a cycle edge. There are at most two variables, since the cycle is longer than four. If there are two, their source edges are adjacent. The diagonal coefficient is four minus two. The off-diagonal is $-2$ when there are two variables. Indeed the disjoint replacements have $A_iY_i=0$ while the two crossed pairings each contribute one. Thus each block is positive semidefinite.
3. **Two adjacent vertices.** Let these be $a,b$. The variables are a diagonal $Y_{ab}$ and two possible chord changes in the neighboring edge slots. For the diagonal entries $d_j$, the linearized cubics with two equal edges imply $d_j+d_{j+1}=0$ except on the two neighboring edges. This includes the edge $ab$ itself. Thus the diagonal is a linear combination of the alternating diagonal on the whole cycle and a diagonal supported at $a,b$ with opposite entries. An infinitesimal coordinate rotation in $a,b$ removes the second term, changing just the two neighboring slots as well. This is a Hessian kernel direction since orthogonal conjugation preserves the objective within the matrices and the point is stationary. The remaining diagonal anticommutes with every edge. The two still unused repeated-edge cubic equations now force the two chord coefficients to vanish. The alternating diagonal has $K$ eigenvalue eight, and the gap between it and the deleted slot is not zero. In fact the gap is $4d_a^2$ since its product with that edge vanishes. Its contribution is $6\|Y_{ab}\|^2-4d_a^2\ge0$.

There are no zero characters in the normal matrix motions because an edge cannot replace itself. This calculation proves semidefiniteness without any smoothness assumption on the constrained locus.

## The remaining summands

Use [CycleReview](CycleReview.md) for the detailed decomposition. Each twisted summand has a positive margin of at least $11/4$. For a shortest momentum $v$, write $L,R$ for the two squared lengths on the cycle bipartition with $L\ge R$ and $L+R=4$. For unit velocity coefficients the quadratic form is at least
$$
 6-\sum_i v_i^2 v_{i+1}^2-L .
$$
A coordinate line gives at least two. In every other case $v_i^2\le1$, so the sum is at most $2R$. Equality at zero would require $L=R=2$ and every positive entry of the $R$ side to have both neighbors of squared size one. There are at least two such positive entries, and exactly two available vertices on the other side. This would force a four-cycle inside the 24-cycle, impossible. Thus every momentum block is strictly positive. There are only finitely many.

## Consequence

Even a complete second-order necessary condition with exact lifting at singular frames cannot by itself separate this example from a minimum. A global comparison or higher-order information is required. The [explicit descent](CycleReview.md) works at a **different** orientation in the same connected constant-value family. The orientation must not be changed when asserting a local result.
