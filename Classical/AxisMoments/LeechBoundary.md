# Where a local maximum becomes a saddle

[Overview](README.md) · [One large derivative suffices](Slope.md) · [Earlier measurement of the 276 lines](../Notes/HairObservable.md) · [Arithmetic](slope.py)

**Classical research draft for review · 11 December 2026.** This calculation takes place in the known Moonshine example with its standard real form. We have yet to derive this family of critical points in an unknown vertex operator algebra.

There are whole open sets of directions in the Leech lattice space that give local maxima of the multiplication cubic. Choose a direction as far as possible from losing this property. There are **552 equally short ways to reach the boundary**. Their initial tangent vectors form the classical 276 equiangular lines in 23 dimensions. At each arrival point, one extra direction enters the kernel of the second derivative. Its square and the direction itself give two perpendicular Ising vectors.

This also explains a failed strategy. Ruling out all local maxima of charge at least one would contradict the known example. It matters whether one is comparing nearby values or searching for the global maximum.

## Which directions give local maxima?

In the construction from the Leech lattice $\Lambda$, each unit direction $u\in\mathbb R^{24}$ gives a Virasoro vector of charge one,

$$
 e(u)=\tfrac12 u(-1)^2\mathbf1 .
$$

The unit vectors $\sqrt2\,e(u)$ form a real projective space of critical points of $Q(x)=(x^2,x)$, all at height $2\sqrt2$. For $v\perp u$, write $y_v=u(-1)v(-1)\mathbf1$. This is the derivative of $e$ in direction $v$, and $v\mapsto y_v$ is an isometry.

Use the [weight-two multiplication in the even lattice algebra](https://arxiv.org/pdf/1202.6107#page=4) and the [twisted part of the construction](https://arxiv.org/pdf/1705.09022#page=4). The spectrum of $L_{e(u)}$ on weight two is as follows.

| Space | Dimension | Energy |
|---|---:|---:|
| Line of $e(u)$ | 1 | 2 |
| Mixed oscillators $y_v$ | 23 | 1 |
| Quadratics in directions perpendicular to $u$ | 276 | 0 |
| Even momentum lines $X_\alpha$ for $\{\pm\alpha\}$, $\|\alpha\|^2=4$ | 98,280 | $h_\alpha=(\alpha,u)^2/2$ |
| Twisted half oscillator perpendicular to $u$ | $23\cdot4096$ | $1/16$ |
| Twisted half oscillator along $u$ | 4,096 | $9/16$ |

In the twisted part the ground energy is $24/16$, with $1/16$ from each direction. One half oscillator raises the total to two. On the unit sphere the sign of the second variation on a transverse eigenvector of energy $h$ is the sign of $h-1$, by the [constrained derivative formula](MixedMaximum.md#a-degree-seven-test).

If every $h_\alpha<1$, the Hessian is negative definite normal to the projective family. In local normal coordinates the linear term vanishes along the family and the quadratic term is uniformly negative in the normal directions near the chosen point. Hence we have a non-strict local maximum in the full weight-two sphere. If some $h_\alpha>1$, the Hessian has both signs.

Suppose $h_\alpha=1$. Orient $\alpha$ so $(\alpha,u)=\sqrt2$ and put $v=\alpha/\sqrt2-u$. This is a unit tangent to the direction sphere. For a unit real representative $X=X_\alpha$ of the momentum line, the lattice products give

$$
 y_vX=(u,\alpha)(v,\alpha)X=2X,\qquad
 X^2=\tfrac12\alpha(-1)^2\mathbf1=4e(\alpha/2).
$$

Both $y_v$ and $X$ are in the Hessian kernel. On their span $Q(sy_v+rX)=6sr^2$. The third-order term along a great circle with tangent in this kernel is the cubic on the tangent. It takes both signs, so the point is a saddle even at equality.

If this is the only momentum line at energy one and all the others are below one, the cubic on the **whole** kernel is

$$
 Q(y_w+rX)=6(v,w)r^2 .
$$

The repeated linear factor determines the line of $X$ by the metric, without a choice of lattice coordinates. Its sign just exchanges the two vectors

$$
 X^2/8+X/\sqrt8,\qquad X^2/8-X/\sqrt8 .
$$

These are perpendicular Ising vectors by the [sharp derivative formula](Slope.md#the-sharp-bound), since $Q(X)=0$ and $\|X^2\|=2\sqrt2$. Equivalently $y_vX=2X$ realizes the [largest energy derivative](Slope.md#a-way-to-find-a-large-derivative).

## The directions farthest from a saddle

Use angular distance in the projective space of **directions** $u$. The forbidden sets $h_\alpha\ge1$ are the closed caps of radius $\pi/4$ centered at the shortest lines $\alpha/2$. Thus the largest open ball consisting of local maxima has radius

$$
 \arccos\sqrt{3/8}-\pi/4 \quad\text{(about 7.24 degrees).}
$$

Its centers are exactly the lines of squared-length-six vectors. This uses the known geometry of the [Leech contact polytope, §3.1](https://link.springer.com/content/pdf/10.1007/s00454-010-9266-z.pdf#page=4). See also [Boyvalenkov et al., §5.4](https://arxiv.org/pdf/2211.00092#page=33). Here is a derivation from the same modular identities used in the search for an axis.

It suffices to show that $\max_\alpha h_\alpha\ge3/4$, with equality precisely at those lines. Use

$$
 P(h)=h(3/4-h)(h-1/12)^2(h-1/3)^2(53/24-h).
$$

This polynomial is monic of degree seven with sixth coefficient $-91/24$. By the [two-energy trace identities](MixedMaximum.md#a-degree-seven-test) at charge one, its sum over all eigenvalues is constant. Those identities require only the commuting decomposition of the stress and holomorphic modularity. Every row of the table except the momentum row is independent of $u$, so $\sum_{\{\pm\alpha\}}P(h_\alpha)$ is constant too.

Take a vector $w\in\Lambda$ of squared norm six, which exists by the theta series $E_4^3-720\Delta$. For $u=w/\sqrt6$, integrality and the minimum applied to $w\pm\alpha$ give $|(\alpha,w)|\in\{0,1,2,3\}$. Each term of the sum vanishes. Hence the constant is zero.

If every $h_\alpha\le3/4$, all summands are nonnegative and must vanish separately. The four roots in this interval give $(\sqrt6\,u,\alpha)\in\mathbb Z$ for every shortest vector. The shortest vectors generate $\Lambda$, so unimodularity implies $\sqrt6\,u\in\Lambda$.

For completeness, the first three trace identities give constant moments of $(u,\alpha)$ of degrees two, four and six. Averaging over the sphere therefore gives, for $j=1,2,3$ and any $b$,

$$
 \sum_{\|\alpha\|^2=4}(b,\alpha)^{2j}
 =196560\,(4\|b\|^2)^j
 \prod_{k=0}^{j-1}\frac{2k+1}{24+2k}.
$$

If the shortest vectors failed to generate, choose $b\in\Lambda$ of least norm outside their integral span. Then $\|b\|^2\ge6$ and $|(b,\alpha)|\le2$ by minimality applied to $b\pm\alpha$. But the ratio of the sixth to fourth sums is $5\|b\|^2/7>4$, a contradiction. The count below shows that $3/4$ occurs at every claimed center.

## Counting the nearest boundary points

For $b=w$ of squared norm six these three sums are $196560,544320,2332800$. With $z=(w,\alpha)$, sum $z^2(z^2-1)(z^2-4)/360$. This counts 1,104 vectors with $|z|=3$. Orienting by $z=3$ leaves 552 equally near caps. The shortest arc to each touches that cap alone. If a second cap met the same point, equality in the spherical triangle inequality would put its center on the same continuation at the same distance.

The initial tangents to these arcs are proportional to

$$
 p_\alpha=\alpha-w/2,\qquad \|p_\alpha\|^2=5/2 .
$$

The shortest vector $w-\alpha$ gives the opposite tangent. For distinct nonopposite tangents, apply the lattice minimum to $\alpha-\beta$ and $\alpha-(w-\beta)$. Thus $1\le(\alpha,\beta)\le2$, so $(p_\alpha,p_\beta)=\pm1/2$. The resulting 276 lines have common absolute normalized inner product $1/5$. They attain the dimension bound. Their unit projectors have Gram matrix with diagonal 1 and off-diagonal $1/25$, hence are independent in the 276-dimensional space of symmetric matrices on $w^\perp$.

The [earlier calculation](../Notes/HairObservable.md#1-a-measurement-giving-all-552-points) recovers these lines by simultaneous eigenvectors. Here they describe the shortest paths to a change in the type of a critical point. A next question is whether the multiplication alone forces a comparable family of critical points before a lattice is known.

Run `python3 -B Classical/AxisMoments/slope.py` from the repository root for the rational moment and count checks. These checks do not establish existence of the family in general.

[Licenses and reuse](../../LICENSING.md)
