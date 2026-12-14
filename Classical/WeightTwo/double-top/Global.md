# One weight in every handle

**Proposed classical reduction for review.** The outstanding question is a bound on a space of rational functions. The test uses no inserted vector chosen in advance, no named symmetry of the candidate and no comparison at any other sewing weight.

Let $V$ be unitary, strongly rational, holomorphic, of CFT type at central charge 24, with $V_1=0$. Use the positive PCT-fixed real form and vacuum norm one. For any such theory, also allowing currents when comparing with the standard examples, define
$$
B_g(V)=[q_1^2\cdots q_g^2]Z_{V,g}.
$$
This is a rational function of $2g$ independent sphere positions in the convention of [Carpi and Codogni, Definitions 3.1–3.2 and Theorem 3.5](https://arxiv.org/pdf/2605.26972#page=17). Each handle inserts the inverse metric of $V_2$ at its two ends. Use the normalized invariant **bilinear** form in this definition.

**Claim.** At $G=2\,952\,000$ the following are equivalent.

1. There is a real charge-one Virasoro vector with at least two energy-two states in $V_2$.
2. $B_G(V)$ lies in the linear span of the $B_G$ of the 71 standard examples.
3. $V$ is isomorphic to Moonshine.

A counterexample would supply a 72nd independent rational function at this single weight, subject to the [rank calculation](Anchor.md). The equivalence itself needs only the list of 29 distinct positive current dimensions for the 70 examples with currents. The argument uses the [local slope bound](Local.md). With the [earlier bound of 2.81](../../AxisMoments/Slope.md), take $G=3\,100\,000$ instead. These numbers are far too large for direct evaluation.

## The global inequality

Put $D=\dim V_2=196884$, $P=\omega^\perp\cap V_2$ over the reals, $d=D-2=196882$, and $xy=x_{(1)}y$. The character is $J+\dim V_1$ by holomorphic modularity, so $D$ is the same even in the comparisons with currents. See [Dong and Mason, §2](https://arxiv.org/pdf/math/0203005#page=4). Use
$$
Q(x)=(x^2,x),\qquad A(x)=\|x^2-Q(x)x\|^2
$$
for unit $x\in P$. Then $A(x)\ge1/3$, since $(x^2,\omega)=2$ and $(\omega,\omega)=12$. Set $H=1270/161$, $N=G-31$ and
$$
J_N(V)=\int_{S(P)}
T_N\left(1+2\frac{A(x)-H}{H-1/3}\right)\,d\sigma(x),
$$
with $T_N$ the Chebyshev polynomial of the first kind and $\sigma$ probability measure. Use the polynomial itself without squaring. For the earlier bound take $H=2.81^2$ with the corresponding $G$.

* Without the double occurrence the [local estimate](Local.md) gives $A\le H$. Hence $|J_N(V)|\le1$.
* With a perpendicular Ising pair we will prove $J_N(V)>10^{20}$, or $>10^3$ with the earlier parameters.

A double occurrence gives a perpendicular Ising pair by the [two top states argument](../free-points/Coincidence.md#what-would-suffice-without-a-lattice). Briefly, the cubic on the full unit sphere has ceiling four by the unitary Virasoro bound at a maximum. If $e$ has charge one and $z$ is unit with $ez=2z$, $z\perp e$, then $e\pm z/\sqrt2$ are perpendicular unit vectors whose cubics average four. Halving them gives the pair. Conversely the sum of the Ising vectors is a charge-one stress with the required two eigenvectors. The pair gives Moonshine by [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10). For the reference use the explicit perpendicular pair from a shortest Leech line. Thus the scalar inequality $J_N(V)>1$ would itself suffice, independently of any membership test.

## A lower bound from a single perpendicular pair

Let $p,q$ denote twice the two Ising vectors, so $p^2=4p$, $q^2=4q$, $pq=0$ and $p,q$ are orthonormal. Write
$$
x_0=(p-q)/\sqrt2,\qquad y_0=(p+q)/\sqrt2,\qquad L=2\sqrt2.
$$
Then $x_0\in P$, $x_0^2=L y_0$, $x_0 y_0=L x_0$ and $(\omega,y_0)=1/\sqrt2$. The uniform direction $z$ in the $d$-dimensional space $P\cap x_0^\perp$ satisfies
$$
\mathbb E (z^2,y_0)=L\mu,\qquad \mu=\frac{D-25}{24d}.
$$
Indeed the full trace of multiplication by $y_0$ is $L D/24$ by [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16). Subtract $L$ on $x_0$ and the diagonal entry $L/24$ on $\omega/\sqrt{12}$. The latter is a compression, with no assumption that the stress line is invariant.

On the latitude $x=c x_0+s z$, $c^2+s^2=1$, $c>0$, we have
$$
\begin{aligned}
L^{-1}\mathbb E(x^2-Q(x)x,y_0)
&= c^2+s^2\mu-3c^2s^2\mathbb E(z,y_0)^2
   -s^4 L^{-1}\mathbb E[Q(z)(z,y_0)]\\
&\ge1-s^2\big(1-\mu+3/d+s^2\sqrt{2/d}\big).
\end{aligned}
$$
The cubic term with two $z$'s drops out by oddness after multiplying by $(x,y_0)$. The bounds are $\mathbb E(z,y_0)^2\le1/d$ and $|Q(z)|\le4$. In the cap $0\le s\le1/24$, Cauchy–Schwarz now gives
$$
\mathbb E A(x)\ge 8(1-.9584/576)^2=:a_0.
$$

For $t\ge-1$ the function $1+T_N(t)$ dominates the convex function that is zero through $t=1$ and $T_N(t)-1$ thereafter. Convexity on the right follows by writing $t=\cosh u$ and observing that $T_N'(t)=N\sinh(Nu)/\sinh u$ is increasing, by pairing the opposite exponents in the finite geometric sum. Jensen on each latitude in the cap therefore gives
$$
1+J_N(V)\ge\frac{\cosh(N\eta)-1}{\pi d\,24^d},
\qquad \eta=\operatorname{arcosh}\left(1+2\frac{a_0-H}{H-1/3}\right).
$$
Here the cap has probability at least $1/(\pi d\,24^d)$ by integrating $\sin^{d-1}\theta$ up to $\arcsin(1/24)$ and bounding the normalizing denominator by $\pi$. Outside the cap the integrand after adding one is nonnegative. In the first case $\eta>.21199$ and $N\eta-d\log24>85$. For the earlier parameters $\eta>.201855$ and the margin exceeds 41. This proves both stated bounds. The [rational check](check_global.py) uses finite series bounds for the exponentials.

The squared slope has degree six in $x$ because of $Q(x)^2$, but only **two** in the multiplication cubic. That second degree controls the number of handles.

## How one coefficient determines the integral

Write $x*y$ for the primary projection of $xy$ on $P$. For unit primary $x$,
$$
A(x)=1/3+\|x*x\|^2-Q(x)^2 .
$$
Use the elementary even moments of the uniform sphere, namely the sum of pairings divided by $(\dim P)(\dim P+2)\cdots(\dim P+2j-2)$ for degree $2j$. They follow by splitting a standard Gaussian into radius and direction. Thus the integral is a sum of closed contractions with at most $2N$ cubic vertices. On expanding each primary contraction as the full inverse metric minus the contribution of $\omega/\sqrt{12}$, each stress insertion at a vertex leaves the metric times $1/\sqrt3$. Joining the resulting edges and evaluating any bare circles leaves full cubic contractions of no greater size.

In a connected contraction on $v$ trivalent vertices choose a spanning tree. Its complement has $1+v/2$ edges. Cut those edges and use $B_{1+v/2}$, ordering the separate positions to follow the tree. Fuse sibling fields by taking the double pole, which gives the product $a_{(1)}b$. Finish by the fourth pole, which gives the metric since $L_1 V_2=0$. The dual sums reconstruct exactly the cut edges. Disconnected contractions are products of connected values. **The integral is a polynomial function of coefficient data.** Claiming a linear measurement at this genus by sewing all components at once would overcount the available handles.

The same fourth pole on the two ends of an unused handle gives $D$ times the lower coefficient. Therefore $B_{N+1}(V)$ alone determines $J_N(V)$ when $V_1=0$. The integral needs no convergence or sewing away from the common sphere chart.

## A fourth pole sees currents even when every handle has weight two

Allow $t=\dim V_1>0$. Put $\partial=L_{-1}$. The weight-two space is the orthogonal sum of $\ker L_1$ and $\partial V_1$ since $L_1\partial u=2u$ for $u\in V_1$. Here $L_1V_1=0$ follows by pairing with the vacuum. Let $K$ be the endomorphism representing the fourth-pole pairing relative to the invariant form,
$$
a_{(3)}b=(Ka,b)\mathbf1 .
$$
Then $K$ acts as 1 on the first summand and 3 on the second. The quasiprimary formula follows by adjunction. For the other summand the current double pole is $-(u,v)$, and differentiating at both positions gives $6(u,v)$ as fourth pole. The bilinear pairing of the derivatives is $2(u,v)$. The cross terms vanish by adjunction and orthogonality.

Connect $k$ handles cyclically by taking the fourth pole of the second end of each against the first end of the next. This multiplies the remaining function by
$$
p_k(t)=\operatorname{Tr} K^k=D+(3^k-1)t.
$$
With $m$ handles the $m$ polynomials $p_k p_1^{m-k}$, $1\le k\le m$, have distinct degrees $m,m-1,\ldots,1$. They span exactly the polynomials $R$ of degree at most $m$ satisfying $R(D)=3^m R(0)$, since this hyperplane has dimension $m$ and each product satisfies the relation. This is an explicit limitation on this type of interpolation. Even an arbitrary linear combination of closed fourth-pole pairings at fixed $m>0$ cannot yield the constant multiplier 1 as a polynomial in $t$.

In the [current table](../free-points/currents.txt) the 70 nonzero cases have 29 different positive values of $t$, all less than $D$. With $m=30$ interpolate $R(0)=1$, $R(t)=0$ at these 29 values and $R(D)=3^{30}$. If $B_G(V)$ belongs to the standard span, applying this fixed linear combination to 30 handles leaves
$$
B_{G-30}(V)=b\,B_{G-30}(V^\natural)
$$
for the original Moonshine coefficient $b$. Closing all remaining handles gives $b=1$. Now $G-30=N+1$, so the integrals are equal. The strict inequality for the standard compact reference forces the desired pair in $V$. This proves (2) implies (1). We already have (1) implies (3), and (3) implies (2) by invariance of the functions under complex VOA isomorphism. No uniqueness of compact forms is required.

## Independence at weight two alone

[The one-trace proof](Anchor.md) sharpens this bound to genus 14. Here is a separate consequence of the [genus-14 current rank test](../free-points/Free.md). **For every $g\ge30$, the 71 rational functions $B_g$ are linearly independent.**

For $1\le k\le14$ leave $k$ pairs open. Each may consist of one handle or a chain of two, formed by joining one end of each via a fourth pole. Relative to the inverse weight-two metric these choices insert $I$ and $K$. Expand $((K-I)/2)^{\otimes k}$ across the choices. Every term has at least two spare handles. On those use the preceding interpolation with $R(t)=t(D-t)$, valid at every cost $m\ge2$ since both endpoint values vanish. This gives one common multiplier, independent of the chosen lengths. The tensor inserted at every remaining pair is now exactly the inverse metric of $\partial V_1$, equal to one half the double derivative of the current pair.

Consequently $B_g$ linearly determines
$$
2^{-k} t(D-t)\prod_{i=1}^k\partial_{z_i}\partial_{w_i}
 [q_1\cdots q_k]Z_{V,k}.
$$
The mixed derivative is injective here. Before differentiation these current functions decay at infinity in each variable by weight-one quasiprimary covariance. Differentiating in other positions preserves the decay, so undo the derivatives one at a time with zero integration constant. In any relation among the $B_g$, the 70 nonzero cases therefore give a relation among all the current measurements with each column rescaled by the same nonzero $t(D-t)$ across all rows. The rank test kills every such coefficient. Closing all handles then kills the Moonshine coefficient.

**Control.** Products of closed fourth-pole pairings alone cannot distinguish two entries with the same $t$, for example entries 58 and 59. Open chains retain the current products, including the cube measurement which separates those entries.

**First unresolved step.** Prove that the stated $B_G$ of every candidate lies in the standard span, or just that $J_N(V)>1$. Full rank on the 71 examples supplies no upper bound on the dimension after adding a candidate. No new proof of unrestricted Moonshine uniqueness follows here.
