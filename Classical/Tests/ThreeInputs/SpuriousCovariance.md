# A spurious degree-two positive functional in the full trace model

For a primary table with the [assumed trace identities](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) put $s(Q)=\sum_i e_i*(Qe_i)$ in an orthonormal basis. Add the following conditions to the [quadratic equation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/ThirdSolution.md)
$$
Q^2=Q,\qquad \operatorname{tr}Q=r,\qquad s(Q)=0
$$
with $r=98000$. The resulting system has no real or complex solution. At this rank the two required multiplicities would be $4505746000/423$ and $34123894000/81$. Both fail [the integrality test](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md#5-two-integrality-conditions). Every solution projection is real. Even so the system has a normalized linear functional through total degree two, nonnegative on squares of affine linear forms, killing the written equations with all multipliers allowed at that degree. This applies in particular in the known Moonshine table.

On $\operatorname{Sym}^2 P$ let $\pi_0,\pi_F,\pi_h,\pi_\ell$ be the four mutually orthogonal spectral projections of $K$ in descending eigenvalue order. Put $N=196883$, $A=13858/3$, $h=155/3$, $\ell=-7/3$. Choose masses $u_h,u_\ell$ from
$$
u_h+u_\ell=r-r^2/N,\qquad
h u_h+\ell u_\ell=Ar/2-Ar^2/N .
$$
They are positive exactly for $N(A/2-h)/(A-h)<r<N(A/2-\ell)/(A-\ell)$, including $98000$. Both projectors have nonzero rank by the symmetric pair rank calculation. Define
$$
\mathbb E Q=(r/N)I,\qquad
\mathbb E\,|Q\rangle\langle Q|
 =\tfrac{r^2}N \pi_0+\frac{u_h}{\operatorname{rank}\pi_h}\pi_h+
 \frac{u_\ell}{\operatorname{rank}\pi_\ell}\pi_\ell,
\qquad \mathbb E 1=1.
$$
The covariance is positive semidefinite and kills the scalar and slice directions. This proves positivity and all linear conditions including their linear multiples.

To check the quadratic equations, contract the second moment as $M(X)=\mathbb E(QXQ)$. It is scalar on every slice and on the metric line. To see this, consider the six four-slot tensors consisting of three metric pairings and three trees $\sum_l f_{ijl} f_{klm}$ with all pairings of the four open slots. Their span is permutation invariant. It contains all four symmetric projectors by interpolation from the metric projector, slice projector, symmetric identity and symmetric crossing $K$. Recoupling into the order for $M$ preserves this span. Each of these six operators acts by a scalar on the metric and by a common scalar on the slice space, by the first three traces. Thus $M(I)=(r/N)I$ by $\mathbb E\operatorname{tr}Q^2=r$, and $M(F_x)=(r/2N)F_x$ since
$$
\sum_i \langle F_i,M(F_i)\rangle=\mathbb E\langle Q,K(Q)\rangle=Ar/2 .
$$
The latter equality is exactly the expected cyclic form of the original equation,
$$
2 Q F_x Q=QF_x+F_x Q-F_{Qx}.
$$
This establishes all claims at this truncation. Any noninteger $r$ in the same interval gives the identical control without using the rank congruences at all.
