# From a near maximum to an exact rotation

**A one-vector test under the four trace laws · 14 December 2026 · AI-generated proof proposal**

Let $`B`$ be a real commutative algebra of dimension $`196884`$, with a positive invariant inner product, $`\omega x=2x`$, $`\|\omega\|^2=12`$, and the [four mixed primary trace laws](https://maraalexeev.github.io/monster-route-lean/reconstruction.html#Recovery-trace-rules-used). For a unit vector $`x`$, write

```math
f(x)=(x^2,x),\qquad A(x)=\|x^2-f(x)x\|^2.
```

This squared length measures how much the square points away from the original line. It is also one ninth of the squared length of the gradient of the cubic on the sphere.

**Proposed theorem.** Always $`A(x)\le 8`$. If even one real unit vector has $`A(x)\ge 8-10^{-9}`$, the table has a pair of perpendicular charge-half axes. Their sum $`e`$ has a 23-dimensional space $`E`$ of directions $`p`$ satisfying $`ep=p`$. The axes supply all 24 matrix coordinates by the [direct construction](PairRoute.md).

The qualifying direction $`x`$ need not itself be a tangent. The conclusion constructs the starting point and its tangents separately. This theorem depends on the [charge gap](Gap.md) and its cited rigidity results. It gives no lower bound near 8 on the maximum in an arbitrary table.

## 1. One high value produces two high values

If $`A(x)=0`$ the upper bound is immediate. Otherwise use [the plane calculation](PairRoute.md) to write

```math
\mu=\sqrt{A(x)}=cs\big(c f(u)+s f(w)-k\big),\qquad
 u\perp w,\quad c^2+s^2=1,\quad c,s>0,\quad k\ge0.
```

Here $`u,w`$ are orthonormal. Since $`f\le4`$ and $`cs(c+s)\le1/\sqrt2`$, the squared slope is at most 8. If $`A(x)\ge8-10^{-9}`$, then

```math
2\sqrt2-\mu\le\frac{10^{-9}}{2\sqrt2+\mu}<2\cdot10^{-10}.
```

As $`\mu\gt 2.82`$ we have $`cs\gt 0.49`$, so both $`c^2s`$ and $`cs^2`$ exceed $`0.2`$. Each of the nonnegative terms

```math
c^2s(4-f(u)),\quad cs^2(4-f(w)),\quad csk
```

is at most $`2\sqrt2-\mu`$. Thus both cubic values exceed $`4-10^{-9}`$.

## 2. Replace each by an exact peak

For any unit $`u`$ with $`f(u)\gt 4-10^{-9}`$ take the connected component containing it in the open set $`f\gt 4-2\cdot10^{-9}`$ on the sphere. Maximizing on its compact closure gives a maximum $`p`$ in the component, because the boundary has the threshold value. At this point $`p^2=f(p)p`$. The stress $`2p/f(p)`$ has charge

```math
8/f(p)^2 < 8/(4-2\cdot10^{-9})^2 < 1/2+10^{-9}.
```

By [the charge gap](Gap.md) and the lower bound $`1/2`$, we get $`f(p)=4`$. Call such a unit vector a peak.

Every vector in this component lies within $`10^{-4}`$ of $`p`$. Indeed, for a unit vector $`z`$ at distance $`r`$ write $`z=bp+y`$ with $`b=1-r^2/2`$ and $`y\perp p`$. On $`p^\perp`$ the largest eigenvalue of $`L_p`$ is 1, by the [axis spectrum](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Reconstruction/Foundations.md). At $`r=10^{-4}`$,

```math
f(z)\le 4b^3+3b(1-b^2)+4(1-b^2)^{3/2}
 \le4-(3-3r^2/4-4r)r^2<4-2\cdot10^{-9}.
```

The component cannot cross this sphere. Applying the argument to $`u,w`$ gives peaks $`p,q`$ with $`|(p,q)|\lt 2\cdot10^{-4}`$.

## 3. Why almost perpendicular means perpendicular

Here is a useful separation argument that uses no classification of pairs. For two distinct peaks the difference $`d=q-p`$ satisfies

```math
(4I-2L_p)d=d^2 .
```

Since $`L_p`$ has spectrum $`4,0,1,1/8`$, the left side has norm at least $`2\|d\|`$. The cubic and Norton bounds give $`\|d^2\|\le4\|d\|^2`$, so distinct peaks are at least $`1/2`$ apart.

Decompose $`q`$ into its four $`L_p`$ components. Negating its $`1/8`$ component is an algebra symmetry by the axis rules. If this component is nonzero, the reflected peak is distinct, so that component has norm at least $`1/4`$. If the component is zero, restrict to the even subalgebra. There, negating the energy-one component preserves products by the same rules. A nonzero energy-one component again has norm at least $`1/4`$.

Write $`\alpha=(p,q)`$. If either component is nonzero, we obtain

```math
4\alpha=(L_p q,q)\ge (1/8)(1/4)^2,\qquad \alpha\ge 1/512.
```

If both vanish then $`q=\alpha p+z`$, $`pz=0`$. Taking the $`p`$ coefficient in $`q^2=4q`$ yields $`\alpha^2=\alpha`$. Thus different peaks have overlap zero or at least $`1/512`$. Here $`2\cdot10^{-4}\lt 1/512`$, so the peaks are perpendicular.

Now $`a=p/2`$ and $`b=q/2`$ are the desired axes. [The direct construction](PairRoute.md) gives the 23 directions at $`e=a+b`$, their scores and the 24 coordinates. In particular $`(p-q)/\sqrt2`$ has $`A=8`$ exactly. A value in the stated interval forces attainment somewhere, even though that particular value may be less than 8.

## 4. A version involving two eigenvalues

For any unit $`y`$ let $`\lambda_2(L_y)`$ be its second largest multiplication eigenvalue, counting multiplicity. In the plane of the top two orthonormal eigenvectors the odd cubic has a unit zero $`x`$, by continuity along a semicircle. Then

```math
\lambda_2(L_y)\le(x^2,y)\le\|x^2\|=\sqrt{A(x)} .
```

Hence $`\lambda_2(L_y)\ge\sqrt{8-10^{-9}}`$ also suffices. At perpendicular peaks use $`y=(p+q)/\sqrt2`$ to get two eigenvalues $`2\sqrt2`$. On the compact sphere the two tests have the same consequence near the endpoint. This argument does not identify their maxima at lower values.

**Relation to earlier work.** The [earlier slope test](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/AxisMoments/Slope.md) and [sharper local result](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/WeightTwo/double-top/Local.md) give much wider tolerances for unitary vertex algebras. Those proofs use a discrete list of charges and results on pairs of axes. The small tolerance here works with the four mixed trace laws alone. The new steps are a quantitative gap using approximate signs, the elementary overlap estimate and the direct route to the full matrix algebra. No claim of priority is made.
