# Can the sides and diagonals change places?

*AI-generated classical argument for independent review · 15 December 2026 · [Exact checks](antipode.py) · [The common antipode](Antipode.md)*

Draw the positions of one outside switch on a triangle, using the [six counters](OnePair.md). A **step** transfers one unit between two counters. Two steps on disjoint pairs of counters can be made in either order. They draw a square with the four positions as corners. Call its opposite corners a **diagonal**.

Draw two graphs on the same positions, joining steps in the first and diagonals in the second.

**Theorem.** The two graphs are isomorphic exactly when the five path switches detect every moved position, equivalently when [the cube shortcut](Cube.md) exists. In that case a single permutation interchanges steps and diagonals. It can be chosen to have order four, but no involution will do.

## Counting diagonals

Write $\delta_{ij}=e_i-e_j$. The step differences are the $\delta_{ij}$, and the diagonal differences are the permutations of
$$
(1,1,-1,-1,0,0).
$$
We recall the facts needed from the [position calculation](OnePair.md). The counters sum to zero. Reduce them modulo the common order $m>1$ of the transfers, with no reduction for infinite order. The only further identifications are by a subgroup of the constant vectors. At $m=2$ there are no further identifications. Detection is equivalent to obtaining
$$
W=\{v\in\mathbb F_3^6:\textstyle\sum_i v_i=0\}/\langle\mathbf1\rangle .
$$

Suppose $m>2$. There are at most 30 steps at a point and initially 90 choices of diagonal difference. For the graphs to be isomorphic two of the 90 must coincide. Their common shift preserves the set $\{0,1,-1\}$. It is nonzero, so it takes zero to $1$ or $-1$. Translation by either preserves this set only at $m=3$. The identification then kills the whole constant line, giving $W$.

The binary example shows why counting alone falls short. Both valencies are 15. The steps have a clique of size six, namely zero and the five $\delta_{1j}$ with $j\ne 1$. Translate any diagonal clique to contain zero. Its other members have weight four, and the two places omitted by each must be disjoint from those omitted by every other, since their difference also has weight four. Thus the clique has size at most four.

## Turning the square

The dot product descends to $W$. Put
$$
u=\delta_{12},\qquad v=\delta_{34},\qquad w=\delta_{56},\qquad
a=(1,1,-1,-1,0,0).
$$
These form an orthogonal basis with squared lengths $2,2,2,1$. Define
$$
Ju=u+v,\qquad Jv=u-v,\qquad Jw=a,\qquad Ja=-w.
$$
On the square spanned by $u,v$, the sides go to the diagonals, and the diagonals $u+v,u-v$ go to $-u,-v$. On the whole space
$$
J^2=-I,\qquad Jp\cdot Jq=-p\cdot q.
$$

The 30 steps have squared length two. The 90 diagonal vectors fall into 30 classes of three under constant addition, all of squared length one. The remaining 20 nonzero positions are the permutations of $(1,1,1,0,0,0)$, of squared length zero. Indeed these are distinct modulo constants, and the counts exhaust the 81 positions. Thus $J$ interchanges the two drawings everywhere.

## Why no involution works

First recover the linear structure from the step graph. At zero label a neighbor $\delta_{ij}$ by $ij$. Two distinct labels are adjacent just when they agree in their first or last place, or are reverses. Reversed labels have no common neighbor within this neighborhood. Hence the cliques of size five are exactly the six rows and six columns. Their intersection graph is the connected bipartite graph $K_{6,6}$ with a perfect matching removed. An automorphism must preserve or interchange the two families, and the missing matching forces the same permutation on both. Its action on the labels is therefore a coordinate permutation, possibly followed by negation.

After removing a translation and such a signed permutation, a step automorphism fixes zero and all its neighbors. At $p=\delta_{ij}$ it already fixes the whole row
$$
p+\delta_{jk}\qquad(k\ne j)
$$
of the neighborhood of $p$. Only the identity fixes a row pointwise. Repeating this argument along paths fixes every point, since the steps generate $W$.

Consequently any isomorphism from steps to diagonals is affine, by composing with $J^{-1}$. Its linear part $A$ negates the dot product. An involution would give $A^2=I$, so the two eigenspaces would be complementary and the form would vanish on each. Nondegeneracy would pair them perfectly, giving two planes and Gram matrix
$$
\begin{pmatrix}0&B\\ B^{\mathsf T}&0\end{pmatrix}.
$$
Its determinant is a square, whereas our orthogonal basis gives determinant $2$, a nonsquare in $\mathbb F_3$. This is impossible.

## A one-way turn is too weak

In the [full ternary example](five_switches.py) retain the constant vector. The four displayed basis vectors together with $\mathbf1$ form a basis of the five-dimensional sum-zero space. Extend the same formulas by fixing $\mathbf1$. This linear bijection has order four and turns the chosen square exactly as before.

Every step still goes to a diagonal. Indeed each diagonal of $W$ has three lifts and all three are diagonals, since adding a constant merely cycles the three pairs of entries. Yet there are now 90 diagonals at each point and only 30 steps. The reverse requirement fails, and the nonzero constant positions escape detection.
