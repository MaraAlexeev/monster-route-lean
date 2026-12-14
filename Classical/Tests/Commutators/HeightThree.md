# Why the remaining geometry is impossible

**Proposed classical lemma.** At tensor order $s\ge3$ on a block with $d\ge7$ active directions, the leading quadrics have height at least four. In the seven-variable problem, their common complex projective zero set therefore has dimension at most two. This rules out the remaining three-dimensional component.

The key is a trace estimate. The equations give one radial direction in which the operator can be large. We will show that either possible geometry would require it to be large on a whole subspace, even after averaging with a carefully chosen weight. Three dimensions already suffice for a contradiction.

## 1. A trace bound with a weight

Use the [moment construction](Moments.md) on the smallest active affine space $x=\rho+y$, $y\in U$, $\rho\perp U$, $\dim U=d$. The brackets satisfy $[p]\ne0$ for every nonzero affine polynomial $p$, and $\mu(p^2)=\|[p]\|^2$. Write
$$
 F(x)=x*x-92x,\quad F_x v=x*v,\quad J(x)=2F_x-92I,
 \qquad D=(F_x+2I)/3 .
$$
Thus $J=6(D-16I)$. Put $n=564$, $R=94/3$ and $P_x=xx^t/n$. The [spectral calculation](Moments.md) gives, as zero-bracket relations,
$$
 (x,x)=n,\qquad F(x)=0,\qquad D x=Rx,\qquad
 h(D)=h(R)P_x,\quad h(t)=t(t-1)(t-8).
$$
All products below are tested by $\mu$ within its degree limit $2s+1$.

**Trace lemma.** For any real subspace $E$ of dimension $e\ge3$ and nonzero affine $p$,
$$
 \mu\!\left(p^2\operatorname{Tr}_E J(x)\right)
 \le (140-48e)\,\mu(p^2)<0 . \tag{1}
$$
The trace means the sum of the diagonal entries on an orthonormal basis of $E$. Invariance of $E$ is unnecessary.

To verify this, let $p_j$ be the quadratic interpolation polynomial at $j$ for the labels $0,1,8$. It is one there and zero at the other two labels. Set $B_j=p_j(D)-p_j(R)P_x$. Then
$$
 8I-D+(R-8)P_x\equiv\sum_{j=0,1,8}(8-j) B_j^2 .
$$
Indeed $8-t-\sum_j(8-j)p_j(t)^2$ is divisible by $h(t)$ with quotient of degree at most one. Substitute $D$, use $h(D)\equiv h(R)P_x$, and use $DP_x\equiv RP_x$, $P_x^2\equiv P_x$ in the correction terms. This uses degree at most four. After multiplying by $p^2$ the cost is at most six and the squares have factors of degree at most three.

The total weighted contribution of the radial projector to the partial trace is at most $\mu(p^2)$, because $\mu(p^2\|\operatorname{pr}_E x\|^2)\le n\mu(p^2)$ by the sphere equation and positivity on the perpendicular coordinates. Taking the trace gives (1), since $6(R-8)=140$.

In particular, the following situation is impossible. We cannot simultaneously have
$$
 \operatorname{pr}_E J(x)|_E=\delta(y) B,\qquad [\delta p]=0, \tag{2}
$$
where $B$ is constant, $\delta$ is affine and $p$ is nonzero affine. Indeed $\mu(\delta p^2)=0$ would make the left side of (1) zero. This also excludes an identically zero compression.

## 2. Where a large component can lie

Let $K$ be the homogeneous quadratic parts of all polynomials of degree at most two with zero bracket. It contains $q(y)=(y,y)$ and the components of $y*y$. Every leading quadratic has a unique lift because no nonzero affine polynomial has zero bracket. By [the rank test](OneMore.md#1-initial-reduction-and-a-rank-test),
$$
 m=\dim K\ge d,\qquad
 \dim\operatorname{pr}_U\mathcal B\ge d-1, \tag{3}
$$
where $\mathcal B$ is the span of the coefficient vectors of $F(\rho+y)$. These estimates hold for arbitrary $d$ at $s\ge3$.

Suppose $K$ has height at most three over $\mathbb C$. Take an irreducible component $Z$ of dimension at least $d-4$ in its projective zero set. Only its reduced structure is used. Let $V$ be its complex vector span.

We use the elementary bound that a positive-dimensional irreducible projective variety spanning its ambient projective space, with codimension $c$, lies on at most $c(c+1)/2$ independent quadrics. For $c=0$ this is immediate. Otherwise project from a smooth point. The image closure still spans, and has the original dimension. A dimension drop would force the general line of projection through another point of the variety to lie in the variety and hence in the tangent space at the center. That would put the whole variety in a proper linear subspace. The differentials of the quadrics at the center span at most $c$ dimensions. Those quadrics with zero differential there descend to the projected variety, since in coordinates with center $[1:0:\ldots:0]$ they do not use the first coordinate. Induct on $c$.

If $V=U_{\mathbb C}$, the bound gives $m\le6$, impossible. At the other extreme, $\dim V=d-3$ would make $Z$ the whole projective space of $V$. This would give a totally isotropic subspace of dimension $d-3>d/2$, impossible for $q$. These are all the possibilities except
$$
\begin{array}{c|c}
\dim V & \dim(K_{\mathbb C}|_V)\\ \hline
d-1 & \le3\\
d-2 & \le1 .
\end{array}
$$

**Conjugation matters.** If $V$ is a nonreal hyperplane, its conjugate gives the same restriction bound. The restrictions agree on their intersection, imposing at least one condition since $q$ is nonzero there. The kernel of the two restrictions on quadrics is spanned by the product of the defining linear forms. Thus $m\le3+3-1+1=6$.

If $\dim V=d-2$, the restrictions to $V$ and $\bar V$ are multiples of $q$. The coefficients agree since the intersection is defined over the reals and has positive dimension as a vector space. If $V+\bar V=U_{\mathbb C}$, the simultaneous kernel has dimension four. Indeed, after splitting off the intersection, the only terms left pair the two complementary two-spaces. Hence $m\le1+4=5$. If $V\ne\bar V$ and their sum is a hyperplane, the restrictions to the sum are combinations of $q$ and the product of the two defining forms inside that sum.

There are therefore two cases. Either $V$ is the complexification of a real space $E$ of dimension $d-2$, or there is a real hyperplane $E$ with $\dim(K|_E)\le3$. In the hyperplane case $Z$ spans $E_{\mathbb C}$ or the conjugate pair together spans it. For the pair the bound on the restrictions is two.

## 3. Two coordinates outside the span

Here every component of $v*v$ on $E$ is proportional to $q(v)$. Polarization gives
$$
 v*w=(v,w)g\qquad(v,w\in E)
$$
for one real $g$. Symmetry of the cubic gives $g\perp E$, by pairing the square of one unit vector with a perpendicular vector. Write $x=\rho+v+z$ with $v\in E$ and $z$ in the two remaining active coordinates. Then
$$
 \operatorname{pr}_E F(x)=\delta(z)v+c(z),\qquad
 \operatorname{pr}_E J(x)|_E=\delta(z)I ,
$$
where $\delta(z)=2(g,\rho+z)-92$ and $c(z)=\operatorname{pr}_E((\rho+z)*(\rho+z))$.

If $\delta=0$ identically we already contradict (1). Otherwise polynomials of degree at most two in $z$, modulo $\delta$ times affine polynomials in $z$, have dimension $6-3=3$. There are $\dim E=d-2\ge5$ components of $c$. Thus some nonzero $a\in E$ satisfies $(a,c(z))=\delta(z)l(z)$ for an affine $l$. Pairing the equation with $a$ gives $[\delta p]=0$ for $p=(a,v)+l(z)$. This is exactly the impossibility (2).

## 4. One coordinate outside the span

We first show that the cubic $f(v,w,z)=(v*w,z)$ vanishes on $E^3$. Let $D_0$ be the span of $\operatorname{pr}_E(v*v)$ for $v\in E$. Its dimension is the number of independent components of this projected square, at most three. By symmetry, inserting a vector of $E$ perpendicular to $D_0$ in any slot gives zero. Thus every projected component depends only on the coordinates in $D_0$. The positive definite form $q|_E$ is independent of these components, so $\dim D_0\le2$.

If $Z$ spans $E_{\mathbb C}$, any nonzero projected component would be a quadratic in at most two variables, hence a product of linear forms over $\mathbb C$. Since $Z$ is irreducible it would lie in one of the hyperplanes, a contradiction. For a conjugate pair, $\dim(K|_E)\le2$ gives $\dim D_0\le1$. A nonzero projected component would be a multiple of a square and its hyperplane would contain the entire spanning union. This proves the vanishing in both cases.

Take a unit normal $a$ inside $U$ and write $x=\rho+v+ta$, $v\in E$. The projected square equation and its derivative along $E$ have the form
$$
 \operatorname{pr}_E F(x)=(A+tB)v+c_0+c_1t+c_2t^2,\qquad
 \operatorname{pr}_E J(x)|_E=A+tB .
$$
Here $A,B$ are fixed symmetric operators on $E$. The projection of $\mathcal B$ to $E$ has dimension at least $d-2$ by (3). The leading quadratic components of the projected equation have that same span dimension by uniqueness of lifts. They come from $tBv+c_2t^2$, so $\operatorname{rank}B\ge d-3\ge4$.

The components of $Bv\wedge Av$ all belong to $K|_E$. To see this, take the exterior product of $Bv+c_2t$ with the projected equation. The degree-three terms cancel. The remaining polynomial has zero bracket since we multiplied zero brackets by linear forms. Restricting its quadratic part to $t=0$ gives the asserted components.

Put $S=\operatorname{span}\{Bv\wedge Av:v\in E\}$. Its dimension is the number of independent component quadrics, at most three. If $\operatorname{rank}B=4$, the kernel of $B$ is nonzero, and $q|_E$ is independent of these quadrics since they vanish there. In that case $\dim S\le2$.

Suppose $b=Bv$ and $c=Av$ are independent for some $v$. Project $S$ to the exterior square of $E/\mathbb R b$. The kernel contains $b\wedge c\ne0$. By polarization the image contains the classes of $Bw\wedge c$ for every $w$, since the other term $b\wedge Aw$ disappears. These span at least $\operatorname{rank}B-2$ dimensions, since only vectors in $\operatorname{span}(b,c)$ are lost from the image of $B$. Thus
$$
 \dim S\ge\operatorname{rank}B-1,
$$
contradicting the upper bounds for every possible rank.

It follows that $A=\lambda B$ for a real scalar $\lambda$. Indeed test two vectors with independent $B$-images and their sum to see that their proportionality factors agree. Every nonzero $B$-image is independent of at least one of these two. Adding an element of $\ker B$ to both test vectors shows that $A$ kills it.

Finally put $\delta=t+\lambda$. Choose $w\in E$ perpendicular to $c_0-\lambda c_1+\lambda^2 c_2$ with $Bw\ne0$, possible since $B$ has rank at least four. The scalar polynomial $(w,c_0+c_1t+c_2t^2)$ is divisible by $\delta$, with affine quotient $l(t)$. Pair the projected equation with $w$. This gives $[\delta p]=0$ for $p=(Bw,v)+l(t)$, a nonzero affine polynomial. The derivative compression is $\delta B$, contradicting (2).

This completes the proof. The leading equations were used to find a linear space. The contradiction uses the affine lifts, their positivity, and the spectrum. No assumption that the leading ideal is reduced, or that the affine equations have a point, entered the proof.
