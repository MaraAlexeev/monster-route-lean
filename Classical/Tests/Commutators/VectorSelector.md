# Characterizing tenth tensors of sets of real axes

**Conditional argument for review, 13 December 2026.** Assume the positive primary table and traces of [AxisCubic](AxisCubic.md). A scalar test on a nonzero real symmetric matrix $M$ on $\operatorname{Sym}^5P$ suffices to prove a real axis exists. It is a sum of squared residuals of degree at most six in $M$. No positivity, prescribed rank, or supplied coordinate operators are required. The reference unnormalized tenth moment passes. Obtaining the comparison for an unknown table remains open.

## 1. Replace a scalar factor by a vector

Use the [known pair data and scalar selector](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/AQuestionAboutAxes.md#1-why-degree-five-is-a-natural-stopping-point-for-interpolation). For axes $e,h$ put $x=48e-\omega$, $y=48h-\omega$. For the nine pair types the ordered list of pairs $p=1024(e,h), r=1024(h,\tau_e h)$ is
$$
(256,256),(32,256),(0,256),(13,13),(4,4),(8,0),(4,32),(6,6),(5,13).
$$
Use $p=1024(e,h)$ and the following polynomial for $r$ with $e=(x+\omega)/48$, $h=(y+\omega)/48$ even away from axes,
$$
r=256+\tfrac{2048}7[256(eh,eh)-256(e,h)-3072(e,h)^2].
$$
Indeed on an axis the sign is $I+\tfrac27[J(J-8I)-3072 ee^t]$ with $J=16L_e$, by the four eigenvalues, and $h^2=2h$.

Define
$$
R=\frac{(p-4)[13(p-8)(p^2+12p-192)-(43p+106)r]}{54867456000}.
$$
On the table $R$ equals one for equal axes, $1/1913625$ for the perpendicular pair, and zero otherwise. The earlier degree-five scalar selector factors as $pR/256$. Remove its factor $p$ and use the actual vector product instead. Define
$$
 C(x,y)=24R\,\operatorname{pr}_P(eh)=\frac R{96}(x*y+2x+2y).
$$
At perpendicular axes $eh=0$ since $L_e$ is nonnegative and $(h,L_e h)=2(e,h)=0$. At equal axes the factor after $R$ is $x$. Thus $C(x,y)=x\,\mathbf1_{x=y}$ in the reference.

The kernel has degree at most five in each variable. Raise every term to bidegree $(5,5)$. In each variable even deficits use powers of $(x,x)/564$. For an odd deficit and a positive degree, replace one $x$ by $(x*x)/92$, averaging over slots, and complete the even deficit. For a constant use $f(x,x,x)(x,x)/(92\cdot564^2)$. Polarize on both sides, symmetrizing in the two blocks if necessary. The resulting matrices $C_i$ on $\operatorname{Sym}^5 P$, indexed by a real orthonormal basis of $P$, are real symmetric. Their bilinear evaluations on $x^{\otimes5},y^{\otimes5}$ equal the displayed kernel components on every pair of complex vectors satisfying the square and norm equations.

## 2. A candidate test

Set $X_i=M C_i$. Require
$$
 [X_i,X_j]M=0,\qquad
 \Big(\sum_i X_i^2-564I\Big)M=0,\qquad
 \Big(\sum_{ij} f_{ija} X_iX_j-92X_a\Big)M=0.
$$
Require also that $M C_i M$, as an array with $5+1+5$ slots, is symmetric in all eleven slots. Each equation holds in the reference for
$$
 M=\sum_x x^{\otimes5}(x^{\otimes5})^t
$$
over the usual orbit. Indeed $X_i x^{\otimes5}=x_i x^{\otimes5}$ and $M C_i M$ is the corresponding eleventh moment. This argument needs the pair data in the reference only.

Suppose $M\ne0$ passes. The matrices $X_i$ preserve $U=\operatorname{im}M$ and commute there. Over $\mathbb C$ choose a common eigenvector $w=Mu$ with eigenvalues $v_i$. The two equations give $v*v=92v$ and $(v,v)=564$. Full symmetry shows that $v\otimes w$ is symmetric in its six slots, by contracting the other five with $u$. Since $v\ne0$ this implies $w$ is a multiple of $v^{\otimes5}$, as one sees in any basis starting with $v$. Rescale $u,w$ to make $w=v^{\otimes5}$.

## 3. Conjugate inputs never give a zero vector

For this complex $v$ take $e=(v+\omega)/48$ and $h=\bar e$. We have $e^2=2e$ and $(e,e)=(e,\omega)=1/4$. Write $b=(e,\bar e)\ge1/4$. As in [the argument at infinity](AxisCubic.md#2-the-decisive-test-at-infinity), the full cubic bound 4 gives $\|e\bar e\|\le 4b$ by adding the squares of the real and imaginary parts. Thus $p=1024 b\ge256$ and
$$
r\le 256-512p/7+2p^2/7.
$$
Seven times the bracket in $R$ is bounded below, with $s=p-256$, by
$$
1524096000+12284064s+26008s^2+5s^3>0.
$$
Also $\operatorname{pr}_P(e\bar e)\ne0$. Otherwise $e\bar e=b\omega/6$ and pairing with $e$ would give $2b=b/24$. This proves $C(\bar v,v)\ne0$.

Consequently
$$
0\ne C(\bar v,v)=\big(u^*M C_i M u\big)_i
=v\,(u^*M u).
$$
The vector in the middle and the scalar on the right are real by symmetry. Thus $v$ is real, giving the claimed Ising axis and a nonzero evaluation functional annihilating every homogeneous multiple of every axis equation at $(t,v)=(1,v)$.

## 4. What the tensor counts

Each eigenline is real, since it is spanned by $v^{\otimes5}$. On the real space $U$ the form $[Mu,Mu']=u^tM u'$ is well-defined, symmetric and nondegenerate. All $X_i$ are self-adjoint for this form. For a normalized common eigenvector $w=v^{\otimes5}$, the identity in §3 gives $[w,w]=1$ since $C(v,v)=v$. Every two different eigenlines have different eigenvalue tuples and are orthogonal. Their span is positive definite. If its orthogonal complement were nonzero, this invariant complement would have a common eigenvector over the complex numbers, contradicting §§2–3. This rules out Jordan blocks without assuming positivity of $M$.

For any real $z$, the coefficient of $w$ in $Mz$ is $[w,Mz]=w^t z$. Hence
$$
 M=\sum_v v^{\otimes5}(v^{\otimes5})^t,
 \qquad \#\{v\}=\operatorname{rank}M=\operatorname{tr}(M)/564^5.
$$
In particular $M$ is positive semidefinite. The test constructs a set of real axes, with no assertion that it contains every axis. Conversely every set with the listed pair data gives a passing tensor.

## 5. Fewer nonlinear comparisons suffice

Keep the commutator and the full symmetry of $T=(M C_i M)_i$. Replace the other two equations in §2 by
$$
 mT=92M,\qquad
 (m\otimes m)M=\frac{92^2}{564}\operatorname{tr}_{12}M .
$$
Here $m$ multiplies two slots to make one. Apply it in the first identity to the coordinate slot and one left slot. In the second use two disjoint pairs of the five left slots. On the right contract one left pair against the metric, leaving three left slots in each case. These identities are necessary in the reference. On contracting the five right slots with $u$ as in §2, the first identity gives $m(v\otimes w)=92w$ and so $v\ne0$. Symmetry again gives $w=v^{\otimes5}$ after rescaling. The same identity now gives $v*v=92v$. The second identity on this tensor gives $(v,v)=564$. The rest of the proof is unchanged.

## 6. The scalar comparison and its limit

Take the sum of squares of the residuals in §5, including the commutator and the difference of $T$ from its full symmetrization. Include the squared difference of $\operatorname{tr}M$ from $564^5$ times the [reference count](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/AQuestionAboutAxes.md#1-why-degree-five-is-a-natural-stopping-point-for-interpolation) if one wants a single comparison also ruling out $M=0$.

If the reference $M$ is expressed by diagrams of cost at most $d$ and one evaluates those diagrams on the candidate, the result is an explicit scalar of cost at most $6d+20$. Indeed $C_i$ uses at most two cubic vertices for $r$, one for the vector output and at most one extra for each variable in raising degree. Each commutator term then uses three $M$ blocks and two $C$ blocks. The other terms have smaller bounds. The scalar vanishes in the reference, so its equality transfers a nonzero dual of the rank calculation in every degree. It suffices to know any nonzero real symmetric $M$ passing the conditions, even without an expression by diagrams.

This differs from [ten-index transfer plus a scalar test](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/SixIndices.md). The vector selector supplies the coordinate operators directly from a single ten-index matrix. It uses no layer projectors or assumption that other invariant joins transfer. This can increase the size of closed diagrams. The [existing obstruction](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/LocalSupport.md) requires at least ten cubic vertices for a tenth-moment formula. At cost ten the upper bound here is 80, beyond current comparisons. Neither a short formula for $M$ nor vanishing of the scalar in all candidates follows here. A rank-one example $M=v^{\otimes5}(v^{\otimes5})^t$ from one real axis passes all tests except the optional count. Thus existence of a passing nonzero matrix is itself as difficult as finding one axis.

[Arithmetic checks](selector.py)
