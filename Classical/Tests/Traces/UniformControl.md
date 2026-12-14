# No loss of rank anywhere after an arbitrarily small perturbation

Classical argument for review, 13 December 2026

Write $N=196883$, $A=13858/3$ and work on a Euclidean primary space $P$ with a symmetric cubic tensor $f$. Set $(F_x y,z)=f(x,y,z)$ and $K(H)=\sum_i F_{e_i} H F_{e_i}$ in an orthonormal basis. Keep the first two trace equations exactly,

$$
\operatorname{tr} F_x=0,\qquad \operatorname{tr}(F_xF_y)=A(x,y).
$$

**Claim.** Arbitrarily close to **any** table satisfying the full hypotheses of [ThreeInputs](../ThreeInputs/ThreeInputs.md), there are positive metric tables satisfying both equations above in which every eigenspace of every nonzero real slice has dimension at most **886**. Thus, for every real $u\ne0$ and every real $x$, even

$$
D*D=P,\qquad D=\operatorname{im}(F_u-xI).
$$

In particular one can meet the first two mixed traces exactly and the higher ones to arbitrarily small uniform error on unit inputs without ever losing a direction. This controls approximation arguments. The perturbations do not supply counterexamples under the exact higher traces.

The same conclusion holds in a neighborhood of any first-two-trace table with

$$
\max_{\|u\|=1}\|F_u\|_{\mathrm{op}}<6,\qquad
K|_{\operatorname{Sym}^2P}>-19 I.
\tag{1}
$$

At a full solution these follow from the [primary slice bound](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md#2-the-variance-on-the-negative-space) $92/\sqrt{564}$ and the [fourth trace spectrum](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/RankIdentity.md#recovering-the-two-traces), whose lower endpoint on symmetric matrices is $-7/3$. The two-block Hermitian model in [StrictNorton](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/StrictNorton.md) satisfies (1) too. Perturbations there retain a positive definite Norton form even on the entire exterior square. That two-block model already violates the third trace and the sharp cubic ceiling.

## Slice variations with few constraints

Use the ordered tensor norm. The normal space to the two trace constraints is spanned by
$$
B(H,l)(a,b,c)=\frac13\sum_{\mathrm{cyc}}\bigl(f(Ha,b,c)+(l,a)(b,c)\bigr), \quad H=H^t,\ l\in P.
$$
Indeed, these are the gradients obtained by contracting the second trace with $H/2$ and the first with $l$. Expanding the squared norm as in [StrictNorton](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/StrictNorton.md#freedom-to-vary-the-cubic) gives
$$
3\|B\|^2=A\|H\|^2+2(H,K H)+(N+2)\|l\|^2+4(H,F_l).
$$
Bound the absolute cross term by $40\|H\|^2+(A/10)\|l\|^2$. Thus under (1)
$$
\|B\|^2\ge1500\|H\|^2+65000\|l\|^2.
\tag{2}
$$
In particular the gradients are independent, and the first-two-trace locus satisfying (1) is a smooth manifold $\mathcal M$.

Fix a unit $u$. The map evaluating a symmetric cubic variation $b$ at $(u,-,-)$ surjects onto all symmetric matrices before imposing the trace constraints. Its adjoint sends a matrix $M$ to $\operatorname{Sym}(u\otimes M)$ and is injective. Hence the codimension of the image on $T_f\mathcal M$ equals the dimension of the space of normals in this adjoint image.

Every such normal vanishes on $(u^\perp)^3$. The map on those normals
$$
B(H,l)\longmapsto(Hu,(l,u))\in P\oplus\mathbb R
$$
is injective. In fact, if both entries vanish then
$$
3B(u,-,-)=H F_u+F_u H+l u^t+u l^t.
$$
Since each nonzero tensor entry uses the coordinate $u$ at least once in an adapted basis,
$$
\|B\|^2\le3\|B(u,-,-)\|^2
\le \tfrac43(6\|H\|+\|l\|)^2
\le96\|H\|^2+\tfrac83\|l\|^2.
$$
Equation (2) forces $H=l=0$. The slice derivative therefore has codimension at most $N+1$, uniformly in $f,u$.

## All real directions at once

Consider $(f,u,x)\mapsto F_u-xI$ on $\mathcal M\times S^{N-1}\times\mathbb R$. Near any matrix of nullity $m$, the stratum of nullity exactly $m$ is cut out by $m(m+1)/2$ independent smooth equations. In coordinates with the invertible $(N-m)$-block first these say that the symmetric Schur complement vanishes, with derivative the identity in its lower-right block.

After composition at least $m(m+1)/2-(N+1)$ equations still have independent differentials, by the slice variation estimate. The incidence at that nullity is locally contained in the manifold cut out by those independent equations. For $m\ge887$ the codimension is at least
$$
393828-196884=196944>N.
$$
The parameter pair $(u,x)$ has only $N$ dimensions. Each local manifold thus projects into a measure-zero subset of $\mathcal M$, using ordinary smooth chart volume. A countable cover and the finite list of nullities suffice. Off this null set all slice multiplicities are at most 886. The property is also open by compactness of the unit sphere and boundedness of the eigenvalues locally.

Now suppose a nonzero $z$ is perpendicular to $D*D$. Then $F_z$ has zero block on $D\times D$. Its rank is at most $2\operatorname{codim}D\le1772$. But its zero eigenspace has dimension at most 886 by the simultaneous conclusion, so its rank is at least $N-886=195997$, impossible.

## Consequences for the determinant

For such a nearby table and $u$ varying over all of $P$, the [degree-six Gram matrix](../ThreeInputs/ThreeInputs.md#a-single-matrix-to-test) $C_3(u)$ with $x=1$ is everywhere positive definite. Indeed the degree-four part built from two inputs already has full rank. More strongly, on the compact sphere $\|u\|^2+x^2=1$ the matrix
$$
M\big((F_u-xI)^2\otimes(F_u-xI)^2\big)M^t
$$
is positive definite, including at $u=0$ where it equals $AI$. Here $M(a\otimes b)=a*b$. Thus the two-input term has a positive lower bound times $(\|u\|^2+x^2)^2 I$ on the whole parameter space. The lower bound depends on the perturbed table.

This excludes arguments depending only on the first two trace laws, open inequalities valid at a full solution, the sign change of $\det(F_u-xI)$, or the Gram sum-of-squares construction. A proof using an exact higher-trace equality, or a non-strict inequality saturated at every solution, could evade the control. The argument leaves the existence question under the full hypotheses unresolved.
