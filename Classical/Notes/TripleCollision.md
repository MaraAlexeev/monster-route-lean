# Why three colliding branch points do not yield the proposed stronger bound

[Overview](../AllSizes.md) · [The sharp bound](SharpSign.md) · [One-ended diagrams](OneEnd.md)

**13 December 2026 · Proposed classical argument for human review**

The suggested strengthening to $m\ge16g+6$ fails at a factor of two. Two computations agree with the bound $m\ge4g+6$ in [the hyperelliptic calculation](Hyperelliptic.md#6-a-collision-criterion).

Let $m$ be the first finite normal degree of the one-point evaluation over all genera and $g$ the first genus attaining it. Assume the extension and double nodal zero in §§2–3 of that calculation. Denote this degree-$m$ symbol by $S$. Let $b\ge2$ now be its actual order at the generic double branch root, measured in the smoothing parameter of the node.

## 1. The scale in the discriminant

Write a double cover as $y^2=f(z)$ with simple branch roots and specialize three of them to $t^2a_1,t^2a_2,t^2a_3$, keeping the other roots general and away from zero. The new elliptic component uses $z=t^2Z$, $y=t^3Y$. The parameter $t$ smooths the node between this component and the main component. Indeed the base sphere node has parameter $t^2$ and the two-fold cover is ramified at each branch of that node. Locally one takes square roots of $z$ and $1/Z$ up to units, with product $t$.

The standard Hodge basis $z^i dz/y$, $0\le i<g$, has one member of order $-1$ on the new elliptic component, namely $dz/y$. Multiplying that member by $t$ gives an elliptic differential. The remaining members give a basis of holomorphic differentials on the normalization of the main component with equation $(y/z)^2=z\prod_{\mathrm{other}}(z-a_j)$ at $t=0$. Thus the Hodge frame to the twelfth power contributes $t^{-12}$. The anti-invariant quadratic basis $z^i(dz)^2/y$, $0\le i\le g-3$, scales on the elliptic chart as $t^{4i+1}$ and allows a simple pole at the main node for $i=0$. It spans the anti-invariant quadratic space with that allowed pole on the main component. The free mark can remain general and away from the collision.

The ordinary discriminant $\Delta=\prod_{i<j}(a_i-a_j)^2$ is the local irreducible-boundary parameter at one double root, up to a unit. This follows by completing the square in the two nearby roots. Hence removing order $b$ removes $\Delta^b$. At a triple collision there are **three differences of order two and each is squared**. Consequently

$$
\operatorname{ord}_t(\Delta^b)=12b,\qquad
 \operatorname{ord}_t(t^{-12}\Delta^b)=12b-12.
$$

The elliptic-tail test requires order at least $12b-12$ as explained below. The existing factors already supply exactly that order. A count giving $6b$ in the first equation would incorrectly force further zeros on the residual polynomial. There is no basis for imposing the resulting extra triple-root condition.

## 2. The elliptic-tail test and a moving pair

On the fixed branch near a genus-one tail the deck transformation restricts to the hyperelliptic involution on the genus-$h$ main component, $h=g-1$, and inversion on the elliptic tail, with the attaching points fixed. The smoothing direction is invariant, since both branch derivatives are $-1$. Thus the anti-invariant conormal is computed by the anti-invariant regular quadratic differentials. The matched double residues are invariant and vanish for this sign. The elliptic factor contributes no anti-invariant quadratic differential with at most one simple pole at its single attaching mark. The anti-invariant conormal is therefore the main space $H^0(K_{\mathrm{main}}^2(p))^-$, independent of the elliptic modulus. This description also holds at the nodal elliptic tail with its two branches exchanged. A rational component with three special points has no quadratic differential with only simple poles there.

The leading symbol extends to these equivariant charts by closure from smooth curves, as in §2 of the linked note. At a corner consisting of the attaching node and the self-node on the tail, their invariant plumbing parameters are independent. On the equivariant chart smoothing the attaching node alone gives the branch of irreducible one-node double covers. Hence $S$ is divisible by the $b$-th power of the self-node parameter throughout that chart, by density. If the tail order of $S$ is $a$, its leading term in the attaching parameter retains the other factor. Moving a general elliptic tail with one base point on a cubic pencil gives $12+a\ge12b$, proving $a\ge12b-12$.

An independent degree calculation tests the same bound without needing a global covariant polynomial. Take a fixed general hyperelliptic curve $X$ of genus $h=g-1$ with quotient map $\rho$ and involution $\iota$. Vary $p\in X$ and glue $p,\iota p$. At the $2h+2$ branch points these two sections cross transversely. Blow up there before gluing. A rational bubble carrying the two sections becomes a nodal elliptic tail. The attaching smoothing parameter has order one in the local parameter on $X$ by the blowup model. Keep the external mark fixed at a general point of $X$ and stabilize also when it meets either moving point.

After dividing by the actual $b$-th power of the unmarked node parameter, the restriction is generically nonzero for general $X$ and fixed general external mark. Use the conormal from the **unmarked** family, then pull back along forgetting the external mark. The primary line contributes $4$ in degree. The Hodge determinant has degree zero by normalization with ordered branches, and the fixed mark has cotangent degree two because of its two transverse collisions. The node conormal contributes $8hb$, since each moving point has cotangent degree $(2h-2)+(2h+2)=4h$ before the external mark is introduced.

The anti-invariant conormal has all summands of degree two on this moving family. Indeed, write $X$ as $y^2=f(z)$ and $x=\rho(p)$. A basis of the anti-invariant quadratic differentials on the normalization with simple poles allowed at $p,\iota p$ is

$$
\frac{z^i(dz)^2}{(z-x)y},\qquad 0\le i\le h-2 .
$$

In homogeneous coordinates the denominator is the determinant of the two homogeneous points $z,x$. This gives $\rho^*\mathcal O(1)$ in the parameter, as can also be seen by the frame near $x=\infty$ obtained by multiplying the displayed frame by $x$. At a branch point use $z=w^2,x=c^2$. The first term is a unit times $w(dw)^2/(w^2-c^2)$. After blowup its limiting main term has an allowed simple pole, and its bubble term vanishes, as seen by writing $w=cu$. The remaining terms behave likewise and the restrictions on the main component stay independent. This gives the claimed splitting, including at the collisions.

Subtracting the elliptic zeros thus gives the necessary inequality

$$
0\le 2m+4+8(g-1)b-2g(12b-12),
 \qquad
 m\ge(8g+4)b-12g-2.
$$

For $b=2$ this is precisely $m\ge4g+6$. It strengthens the bound only if one can independently show $b>2$. Even if the moving-family discussion needs refinement at a deeper boundary, the local discriminant exponent in §1 independently rules out the proposed stronger inference.
