# Seven mirrors and one lost sign

*AI-generated argument for review · 15 December 2026. [The four-coordinate condition](TriangleDimension.md) · [Illustrated explanation](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle)*

**A different question gives the same triangle.** Take six switches in a cycle and a seventh touching just the closing switch. Represent them by distinct complex unitary reflections of order two. Two reflections commute off edges and their product has order three on edges. How few complex dimensions suffice?

In the minimum dimension the first six reflections, acting on complex lines, give exactly $3^4\rtimes S_6$. This is a second way to motivate the small triangle group. It cannot describe the entire seven-generator subgroup of the plane faithfully.

## Why a cube root appears

Give each mirror normal length $\sqrt 2$. Commuting distinct mirrors have perpendicular normals. On an edge the absolute value of the Hermitian inner product is one. Indeed, on the span of two normals $v,w$ the product has determinant one and trace $|\langle v,w\rangle|^2-2$. For order three the trace is $-1$.

The first five mirrors form a path. Rephase their normals one at a time to make neighboring inner products $-1$. Their Gram matrix is that of

$$
 e_1-e_2,\ e_2-e_3,\ e_3-e_4,\ e_4-e_5,\ e_5-e_6.
$$

They span five dimensions. The outside mirror is perpendicular to the five, requiring a sixth dimension. In six dimensions we can choose precisely these coordinates and the outside normal $u=(1,1,1,1,1,1)/\sqrt 3$.

Write $v$ for the closing normal. Its middle four entries are equal by orthogonality. Subtract that common entry from all six coordinates. The result is $a e_1+b e_6$ with $|a|=|b|=1$ by the two end edges. The squared length of the projection onto the path is therefore $2-|a+b|^2/6$. The remaining squared length, in the direction of $u$, is $|\langle v,u\rangle|^2/2=1/2$ by the seventh edge. Thus

$$
 |a+b|^2=3,\qquad \operatorname{Re}(b/a)=1/2.
$$

This means $b/a=-\omega$ for a primitive cube root of unity $\omega$. By changing the phase of $v$ and rotating the perpendicular line, we can arrange $v=e_1-\omega e_6$. These normals meet all the requirements, proving attainability. Complex conjugation exchanges the two choices.

## Why a line and a vector give different answers

The first five reflections permute the coordinates. The sixth swaps the two ends with opposite powers of $\omega$. Following it by the ordinary end swap gives a diagonal matrix with entries $\omega,\omega^{-1}$ at the ends in some order. Conjugates generate all diagonal matrices with cube-root entries and product one. Record the six exponents modulo three. Their sum is zero.

On vectors these matrices have five independent exponents. On complex lines a common scalar has no effect, so the exponent lists are taken modulo constants. Exactly four independent exponents remain. No monomial matrix with a nontrivial permutation is scalar. Thus the first six reflections give precisely the group in the [affine calculation](TriangleDimension.md), with the closing translation chosen up to sign. A nontrivial scalar rotation survives if we keep track of vectors. Both the minimum dimension and the use of lines matter.

## A failed extension

One might hope to use these seven projective reflections as a faithful model of the corresponding seven switches in the full plane. A short signed-permutation argument rules this out, even without identifying the plane group.

Use the [cyclic numbering](Hexagon.md) of the plane. Choose the triangle $(1,13,0,14,12,15)$ and the outside switch $7$. Delete $14$. The remaining six nodes form the $D_6$ tree, forked at $15$ with tips $12,7$ and long arm $1,13,0$. Adding $16$ at $0$ makes $D_7$. Let

$$
 z=(s_{15}s_1s_{13}s_0s_{12}s_7)^5.
$$

In the six-dimensional mirror picture the normals on this tree can be rephased along edges, giving exactly the simple-root Gram matrix of $D_6$. For a direct calculation take successive differences $e_i-e_{i+1}$ for the chain $0,13,1,15,12$ and $e_5+e_6$ at $7$. The product inside the parentheses acts by a signed five-cycle with one sign change, and a sign change on the remaining coordinate. Its fifth power is $-I$, trivial on complex lines.

Yet $z$ is nontrivial in every noncollapsed plane group. In the standard Coxeter presentation of $D_7$ by even signed permutations, add a seventh coordinate and use the difference of the new coordinate and the first at $16$. Now $z$ changes six signs. The product of $z$ with its conjugate by $s_{16}$ changes two signs. Its conjugates include the product $s_7s_{12}$ by permuting coordinates. These identities descend to every quotient of the tree group. Killing $z$ would give $s_7=s_{12}$. The switch at $14$ commutes with $s_7$ and braids with $s_{12}$, so the whole diagram would collapse.

The six-switch group can therefore be modeled faithfully on complex lines under the four-coordinate condition. The seventh mirror is useful for determining the angle. Its inclusion does not justify a faithful action of the larger group. See [the exact checks](triangle_check.py) for the signed permutations and the local coordinates.
