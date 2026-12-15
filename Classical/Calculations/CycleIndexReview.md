# The cycle resists descent through order three

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research local review of [CycleIndex](CycleIndex.md) and [CycleReview](CycleReview.md). The positive stationary example passes. In fact for the stated shortest-frame orientation $U_0$ and all nearby feasible planes,
$$
D(U)\ge 24-C\,\operatorname{dist}(U,U_0)^4.
$$
This excludes cubic-order descent too. The fourth and higher orders remain open.

## Normalization and the whole complement

Use $D=\tfrac12(\|\sum x_i^2\|^2-\sum_{ij}\|x_ix_j\|^2)$. At the cycle $\sum E_i^2=4I$ in the Jordan product, and $\sum_j L_{E_j}^2E_i=(4+1+1)E_i$. Thus $K E_i=2E_i$, the gradient is $4E_i$, and normalizing a normal graph with velocities $Y_i$ subtracts $2\sum\|Y_i\|^2$ at order two. Expansion gives the displayed $Q$ in CycleIndex. The matrix, momentum and twisted parts split by invariance and [the reference actions (1), (4)](../Reconstruction/Recovery.md). Their dimensions sum to $300+98280+24\cdot4096=196884$.

* On the twisted part use ordinary matrix composition and suppress the multiplicity space. Here $L_{E_i}=E_i/2$, $\sum E_i E_i=2I$ and $L_{E_i\cdot E_j}=\delta_{ij}I/4+(E_iE_j+E_jE_i)/2$. The positive square cancels exactly with one half of the last block. This leaves
$$
Q=\tfrac{21}4\|Y\|^2-\tfrac34\sum_{ij}(E_iY_j,E_jY_i)\ \ge\ \tfrac{15}4\|Y\|^2
$$
by Cauchy and the ordinary square sum.
* On a momentum line use $a_i=v_iv_{i+1}$, $B$ the rectangular block of $\sum r_i E_i$, and the two halves $l,h$ of $v$. For unit $r$ the coefficient is
$$
6-\|a\|^2-\|Bh\|^2-\|B^t l\|^2+(l^tBh)^2 .
$$
Aligning bases with the two halves bounds the loss after $\|a\|^2$ by $\max(L,R,4-LR)=L$, where $L\ge R$ are the two squared norms. A coordinate line costs at least two. Otherwise $v_i^2\le1$ by the minimum length. If $R\le1$, then $L+\|a\|^2\le4+R\le5$. Put $R=1+t$ otherwise. Holding the larger side fixed, the maximum edge sum on the smaller side occurs with masses $1,t$ and zeros by linearity. These two vertices have at most one common neighbor. The coefficients they give the larger side are either $1+t,1,t$ or $1,1,t,t$, padded with zeros. With masses bounded by one and total $3-t$, the maximum is at most $2+2t-t^2$ by filling the largest coefficients first. Hence $L+\|a\|^2\le5+t-t^2\le21/4$. Every momentum block costs at least $3/4$.

These are coefficients of squared time. The rotated one-slot descent also checks. The incident cost of the momentum is $8-5/2-15/4=7/4$, and the compensating chord costs three. The cross terms vanish. This explains why changing orientation matters.

## The matrix kernel and the next order

I reran [the exact check](cycle_index.py). The 24 adjacent, 252 nonadjacent and 4,584 four-vertex blocks cover all 6,624 normal matrix variables. The script tests a superset of the linearized space, which suffices. In particular any null velocity satisfying the linearized cubic is in the **unrestricted** Hessian kernel. In the adjacent blocks the only allowed nulls are coordinate rotations, which are unrestricted matrix nulls by stationarity and symmetry. The other blocks are already positive semidefinite before constraints.

After subtracting coordinate rotations every such velocity is hollow and has **no chords of distance two**. Indeed the adjacent rotations remove all diagonals. A distance-two chord in slot $i$ closes a path of two successive cycle edges. If the slot is incident with neither endpoint of the chord, then either the slot is disjoint from the path, so its contribution is alone in the linearized cubic for that triple, or it meets the middle vertex, impossible by degree two. If it meets an endpoint, the three slots are consecutive edges of a path of length three. The two outer-slot coefficients closing either two-edge subpath sum to zero by that cubic. Rotation of the two extreme vertices removes both at once. The additional changed slots have chords of length four. This handles all such paths independently.

Here is an exact identity for any orthonormal list of 24 hollow symmetric matrices $X_i$. Put $R=\sum X_i X_i$ using ordinary composition and $P_{ab,cd}=\sum_i (X_i)_{ab}(X_i)_{cd}$. For each four-set take $x,y,z$ the three entries of $P$ pairing disjoint edges on that set. Then
$$
D-24=\tfrac12\|R-2I\|_F^2+
2\sum_{\{a,b,c,d\}}(x^2+y^2+z^2-2xy-2yz-2zx).
$$
Indeed $D=(\|R\|_F^2-\sum P_{ab,cd}P_{ad,cb})/2$, $\operatorname{tr}R=48$ and $\|P\|_F^2=96$. For repeated indices the second contraction contributes exactly half the corresponding squared norm after grouping by multisets. With four distinct indices the two sums are $8(xy+yz+zx)$ and $8(x^2+y^2+z^2)$. In particular **any hollow plane supported on a graph without a four-clique has $D\ge24$**, since one of the three pairings vanishes on each four-set. This needs no cubic constraint.

Apply the identity to the orthonormalized straight graph of a gauged null velocity. At first order $R'=0$ by the all-ones blocks and hollowness. In a four-set only the two adjacent-source case can have nonzero first derivatives, say $x'=y'$, by the four-vertex blocks. The third pairing $z$ then uses the chord joining the two outer endpoints of that path and the complementary pair. Neither is a cycle edge, since the central vertex has degree two. The distance-two chord is absent on the entire straight graph, so $z=0$. Thus all terms start at order four. Undoing the gauge preserves the cubic Taylor coefficient because matrix conjugation preserves $D$, the gradient vanishes and the original and gauged velocities are unrestricted Hessian nulls.

The gauged kernel even has a spanning family of **exactly feasible** individual straight graphs. Within each surviving two-vertex block take differences of two remaining replacements. Within a surviving four-set take the two equal replacements. Each added chord has length at least three. Two added chords cannot make a triangle with an old edge. In the two-vertex case they either have disjoint ends or join one vertex to the two neighbors of another, and in the four-set case they join one vertex to the two outer ends of the path. Thus the combined support is triangle-free. The two changed slots remain orthogonal and each is divided by $\sqrt{1+t^2}$. All four-set contributions in the identity vanish since the sole possible nonzero disjoint pairings occur equally on the one four-set. The change of $R$ is diagonal. In a difference of replacements going in opposite directions it is zero, giving a constant path. Otherwise two diagonal entries change by $\pm 2t^2/(1+t^2)$, giving $D-24=4t^4/(1+t^2)^2$. These individual lifts do not settle arbitrary superpositions or curved perturbations.

Finally use normal graph coordinates $w$ for an arbitrary nearby feasible plane. Project $w$ orthogonally onto the linearized constraints. The discarded component has size $O(\|w\|^2)$ by Taylor expansion and the fixed linear map on its kernel complement. Write the projection as $k+p$ in the constrained Hessian kernel and its orthogonal complement. The strict transverse bounds place $k$ in the matrix kernel just analyzed. The quadratic term is at least $c\|p\|^2-O(\|p\|\|w\|^2+\|w\|^4)$ since the kernel is unrestricted. The cubic term vanishes on $k$ and satisfies the same error bound. Completing the square proves the stated estimate without any regularity assumption on the feasible set.
