# How many generic inputs see the entire third level?

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research draft, December 15. Use the positive real primary table with the four trace laws, or the corresponding unitary VOA. In the VOA this calculation concerns the alternating weight-three output with the derivative removed. In the abstract version use a Gram realization of the same operator.

**Result checked in [GenericReview](GenericReview.md).** For a general real subspace $W$ of the primary space $E$:

* As soon as $\dim W\ge6527$, pairs **both in $W$** span every alternating output. This threshold is best possible by counting pairs.
* If both sides have dimension at least 217, pairs **one in $W$ and one perpendicular to it** already span every output. I do not know the best threshold for this conclusion. Counting alone would allow 109.
* In particular, in the proposed symmetry dimensions 98,579 and 98,304, each of the three pair types separately spans all 21,296,876 outputs for a general splitting. This holds even in every neighborhood of an exact symmetry splitting, where the mixed and unmixed outputs are instead disjoint. The overlap count in [StateCheck §7](StateCheck.md) is discontinuous there. Its version using principal angles is continuous.

This is a warning about how to search for a symmetry. The equalities below hold for an open dense set with complement of measure zero. Sampling random large subspaces and testing for **exact loss of rank** misses all the exceptional subspaces almost surely. Nothing here rules out their existence.

## How many low-rank forms can occur?

Put $n=196883$ and $Q=R/282$, an orthogonal projector on $\bigwedge^2 E$ of rank $b=21296876$. The image $L$ is isometric to the output space up to a fixed choice of scale. Identify bivectors with skew matrices. The [gap trace](GapOperator.md) gives
$$
 \operatorname{tr}_{u\wedge E} Q = c = \frac{61008}{282}=\frac{10168}{47}=\frac{2b}{n}
$$
for every unit vector $u$. Indeed summing the Gram formula over an orthonormal basis gives the trace of the gap operator for $uu^t$.

For $0\ne A\in L$ of matrix rank $r$, write $V=\operatorname{im}A$, so $V^\perp=\ker A$. Every tangent to the rank-$r$ locus in $L$ belongs to $L\cap(V\wedge E)$. To check this, eliminate the invertible block on $V$ by a Schur complement. The complementary block is quadratic in the mixed blocks, so its derivative vanishes.

Summing the trace bound over an orthonormal basis of $V$ counts the directions in $\bigwedge^2 V$ twice, and all contributions are nonnegative. Therefore
$$
 \dim (L\cap(V\wedge E))\le \operatorname{tr}_{V\wedge E}Q\le cr.
$$
The rank-$r$ locus in $L$ has dimension at most $\min(cr,b)$. One may stratify the real semialgebraic locus into smooth pieces and apply the tangent calculation on each. Normalizing $A$ to unit length saves one more dimension. In either test below, it suffices to show that the bad planes for fixed $A$ have codimension at least $\min(cr,b)$. Indeed the incidence with unit $A$ then has dimension strictly below that of the Grassmannian. There are finitely many ranks, and failure of spanning is a closed rank condition.

## Two inputs from the same side

Failure is equivalent to $W$ being isotropic for some such $A$. Write $m=\dim W$, $r=2p$ and $t=\dim\operatorname{proj}_V W$. The projected $t$-plane is isotropic for a nondegenerate alternating form on $V$, so $t\le\min(m,p)$. Its dimension as a variable plane is $t(r-t)-\binom t2$, since the pair equations have independent derivatives using a dual isotropic frame. Choose also an $(m-t)$-plane in the kernel, then a linear map from the projected plane to the kernel modulo that subspace. Subtracting the result from $m(n-m)$ gives codimension
$$
 (m-t)(r-t)+\binom t2.
$$
This decreases to the largest allowed $t$ (the forward difference is $3t+1-m-r$). If $p\ge m$, the codimension is at least $\binom m2\ge21297601>b$ for $m\ge6527$. Otherwise it is at least
$$
 p(m-(p+1)/2)\ge p(m-1)/2>2pc.
$$
Hence the assertion. At 6,526 inputs there are only 21,291,075 pairs.

## Inputs from opposite sides

Take $m$ the smaller dimension and call that side $W$. Failure means that $W$ is invariant under a nonzero $A$ as above. Since $A$ is skew, its orthogonal complement is invariant too, and $W$ splits over $V$ and the kernel. The $t$-dimensional part on $V$ is complex for $A(-A^2)^{-1/2}$ there. It therefore varies in at most $t(r-t)/2$ real dimensions by the complex Grassmannian formula. The remainder is an $(m-t)$-plane in the kernel. The resulting lower bound on the codimension is
$$
 C=mr+(n-2m)t-\tfrac32 t(r-t).
$$
It equals $(m-t)(r-t)+(n-m-r+t)t+t(r-t)/2$. Since the first two terms are nonnegative, retaining one quarter of each and the full last term gives at least $(m(r-t)+(n-m)t)/4\ge mr/4$. Thus $m\ge866$ suffices immediately.

For $217\le m\le865$ and $r\le r_* = 2(n-2m)/3$ we have $C\ge mr>cr$. For $r_*\le r\le n$ allow all $0\le t\le m$. At $r=r_*$ the lower bound $mr_*$ exceeds $b$. At $r=n$ the minimum occurs at $t=m$ and gives $m(n-m)/2>b$. For fixed $t$, $C$ is affine in $r$, so these two endpoint tests suffice. This proves the second assertion.

## What might improve it

The dimension count $\dim W(n-\dim W)\ge b$ first allows 109. The loss comes from large skew forms with a single singular value on their support, for which every complex subspace is invariant, and the estimate on the dimension of the low-rank locus. A more precise eigenvalue stratification could improve the mixed bound. That would describe generic planes only. To find the first symmetry one needs an **exceptional** splitting, or a global constraint on the continuous angle test.

## A smaller threshold for the primary multiplication itself

**Additional calculation checked in [GenericReview](GenericReview.md).** Write $W*W$ for the span of the primary products and take $m=\dim W$. For a general $m$-plane,
$$
 \dim(W*W)=\min(n,\tbinom{m+1}{2}),\qquad
 \dim(W+W*W)=\min(n,m+\tbinom{m+1}{2}).
$$
Consequently 628 general primary inputs span the entire primary space by pair products alone. With 627 inputs the products are independent and miss exactly **five** directions. Any five of the 627 original inputs complete them to a basis for a general ordered list. Keeping all inputs and their products at 626 misses exactly six dimensions.

For a nonzero real primary $z$, the symmetric slice $F_z$ has rank at least 5,908. In fact by [the second and fourth traces](CompatibleFrames.md), the full multiplication for a unit input has rank at least $4620^2/3612$ by Cauchy, and restricting the form to the primary hyperplane loses at most two. To test the extra requirement $W\perp z$ we restrict once more, again losing at most two. Thus in either ambient space the rank $r$ is greater than $2m$ whenever $m\le628$.

For fixed unit $z$, the condition $z\perp W*W$ says that $W$ is totally isotropic for this symmetric form. Stratifying by the projected dimension $t$ off its radical gives codimension
$$
 (m-t)(r-t)+\tbinom{t+1}2\ \ge\ \tbinom{m+1}2 .
$$
This is the same graph count as above, with symmetric equations. The derivatives are independent by pairing an isotropic basis with dual vectors. Empty strata are harmless. Requiring $W\perp z$ first costs a further $m$ dimensions. Varying the unit $z$ adds at most $n-1$. Over the open dense set of planes having maximal output rank $a$, the fiber of this incidence is either empty or a sphere of dimension $n-a-1$. Thus $a$ is at least the corresponding count of equations, capped at $n$. The reverse inequality is immediate. Larger $m$ follow by inclusion. At 627, some five original vectors suffice, and by permutation each prescribed five works on a nonempty Zariski open. Intersect the finitely many opens.
