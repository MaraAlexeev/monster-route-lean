# When a charge-two subalgebra forces a triangle

[From this triangle to Moonshine](TriangleToMoonshine.md) · [The lattice example](PlaneSaddle.md) · [Physics tests](../PhysicsTests.md) · [Exact arithmetic](triangle_algebra.py)

**Proposed classical argument for human review.** The three shortest vectors in the [lattice calculation](PlaneSaddle.md) give a triangle with a specific multiplication table. We give a way to recognize the whole table from the smallest central charge inside a subalgebra. A single inner product then tests whether the triangle detects a saddle of the ambient cubic.

The two stress tensors play different roles. In the lattice example $a$ comes from the triangle of shortest vectors. The stress tensor $e$ comes from the plane spanned by a vector of squared length six and its rotation. We first work entirely inside the energy-two space of $a$. Only the last step uses $e$.

## The test

Let $V$ be a vertex operator algebra of CFT type with $V_1=0$ and a compact real form. Assume a positive invariant form throughout, normalized to give the vacuum norm one. Use the real weight-two space, its commutative product $uv=u_{(1)}v$, and its cubic $Q(u)=(u^2,u)$. The trilinear form $(uv,w)$ is symmetric.

Take a real stress tensor $a$ of central charge two. Thus $a^2=2a$ and $(a,a)=1$. Define

```math
B=\{v\in V_2^{\mathbb R}:av=2v\},\qquad D=B\cap a^\perp .
```

**Proposition.** Assume $\dim D\ge2$ and the smallest central charge of a nonzero real Virasoro vector in $B$ is $4/5$. Then $D$ has dimension exactly two. It has an orthonormal basis $y,x$ satisfying, for $t=\sqrt{2/3}$,

```math
y^2=2a+ty,\qquad yx=-tx,\qquad x^2=2a-ty.
```

In particular $z=\sqrt{3/2}(y+ix)$ and its compact conjugate satisfy

```math
(z,z)=0,\qquad (z,\bar z)=3,\qquad z^2=2\bar z,\qquad z\bar z=6a,\qquad az=2z
```

with the form extended complex bilinearly. These follow by expanding the three products. The real vector $p=(2a+\sqrt6\,y)/5$ has charge $4/5$.

The smallest-charge hypothesis has two equivalent tests. One can exhibit a charge-$4/5$ vector in $B$ and exclude charges $1/2$ and $7/10$ there. Or one can check that the maximum of $Q$ on the unit sphere in $D$ is $\sqrt{2/3}$. The proof explains these equivalences.

## 1. From critical values to small central charges

For a real weight-two vector $p$ with $p^2=2p$, the modes $L^p_n=p_{(n+1)}$ give a Virasoro action of central charge $2(p,p)$. Indeed $p_{(3)}p=(p,p)\mathbf1$, $p_{(2)}p=0$, and skew symmetry gives $p_{(0)}p=L(-1)p$ for the ambient translation $L(-1)$. Higher products vanish by grading. The mode commutator gives the Virasoro relations. Invariance gives $(L^p_n)^*=L^p_{-n}$ since $V_1=0$ makes every weight-two vector quasi-primary.

Write $\omega$ for the ambient stress tensor. Then $f=\omega-a$ satisfies $f^2=2f$, since $\omega v=2v$ on weight two. For $v\in B$ we have $L^f_0v=0$. Also $fv=0$ and $fa=0$ imply $(f,v)=(f,av)/2=0$. Thus $L^f_2v=0$, and grading and $V_1=0$ give $L^f_nv=0$ for every other $n>0$. Finally

```math
\|L^f_{-1}v\|^2=2(v,L^f_0v)=0 .
```

Consequently $[L^f_0,v_{(1)}]=0$ by the mode commutator. This proves that $B$ is closed under multiplication, also when $f=0$.

For a unit $w\in D$, the derivative of $Q$ in a tangent direction $v$ is $3(w^2,v)$. Since $(w^2,a)=2$, criticality at value $T$ is equivalent to $w^2=2a+Tw$. For $T>0$ put

```math
p=\frac c2 a+\alpha w,\qquad
\alpha=\frac{\sqrt{c(2-c)}}2,\qquad
T=\frac{2(1-c)}{\alpha},\qquad 0<c<1.
```

The last equation has exactly one solution because the right side decreases from infinity to zero. Substitution gives $p^2=2p$ and $2(p,p)=c$. Conversely any Virasoro vector $p\in B$ of charge $0<c<1$ has $(p,a)=(p,p)=c/2$ by invariance, so centering and normalizing it recovers this construction.

For central charge below one, the [unitary Virasoro theorem of Friedan, Qiu and Shenker](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf) requires the following values, in the [notation of Gui, equations (8.3) and (8.4)](https://arxiv.org/pdf/1712.04931#page=54),

```math
 c=1-\frac6{m(m+1)},\qquad
 h=\frac{((m+1)i-mj)^2-1}{4m(m+1)},\qquad
 1\le i<m,\quad 1\le j\le m .
```

The parameters $m,i,j$ are integers. For positive $c$ we have $m\ge3$. Apply this first to the vacuum. The first three positive charges are $1/2,7/10,4/5$, and the critical value decreases with charge. This proves both tests in the statement. We will also use the list for a tangent eigenvector of multiplication by $p$. Such a vector is perpendicular to $p$, so $L^p_2$ kills it. The other positive modes kill it by grading and $V_1=0$. Thus it is a highest weight vector, and its eigenvalue $h$ is rational.

## 2. Three possible tangent weights

Take a maximizer $y$ on the sphere in $D$. We have $Q(y)=t$ and $y^2=2a+ty$. Multiplication by $y$ preserves $\langle a,y\rangle$ and is self-adjoint on $B$. The orthogonal complement of this two-space in $B$ is the tangent space $D\cap y^\perp$, nonzero by hypothesis. Let $x$ be any unit eigenvector there and write $yx=-bt x$. Along the great circle through $y,x$ the cubic is

```math
t\cos^3\theta-3bt\cos\theta\sin^2\theta+Q(x)\sin^3\theta .
```

Its second derivative at zero is $-3t(1+2b)$, so $b\ge-1/2$. At the two points $-y/2\pm\sqrt3\,x/2$ the mean value is $(-1+9b)t/8$. Neither value exceeds $t$, so $b\le1$.

The charge-$4/5$ vector $p$ associated to $y$ acts on $x$ by $h=4/5-2b/5$. The list in Section 1 for $m=5$ and $2/5\le h\le1$ leaves just

```math
(h,b)=(2/5,1),\quad (21/40,11/16),\quad (2/3,1/3).
```

**If $b=1$ occurs, the proof is nearly finished.** The two test points both attain the maximum because their mean does. Their squares equal $2a$ plus $t$ times the point. Adding the two equations gives $x^2=2a-ty$, as required.

The three maximizers just found sum to zero. At each one our list shows that multiplication by that maximizer is strictly negative definite on its tangent space, since every listed $b$ is positive. A nonzero vector of $D$ perpendicular to $x,y$ would lie in all three tangent spaces. Pairing its square with the three maximizers would give three negative numbers with sum zero. Thus $\dim D=2$.

It remains to show that the first case must occur.

## 3. Find a closed three-dimensional space

Suppose $b=1$ is absent at $y$. If weight $2/3$ occurs in the tangent space, choose a unit $x$ maximizing $Q$ in that eigenspace. Otherwise choose a unit maximizer in weight $21/40$, now the entire tangent space. In either case $Q(x)\ge0$ by oddness. The projection of $x^2$ to the chosen eigenspace is $Q(x)x$ by the first derivative test. This includes a one-dimensional eigenspace, where the projection formula is automatic, and allows $Q(x)=0$.

If both weights occur, we also need $(x^2,w)=0$ for $x$ of weight $2/3$ and $w$ of weight $21/40$. We prove this directly in [Section 5](#5-the-vanishing-product). It follows that in every case

```math
 x^2=2a-bt y+Q(x)x .
```

Hence $\langle a,y,x\rangle$ is closed. This is why the next calculation on a circle suffices. At a critical point of the restricted cubic the square has no component outside this three-space, so the point is critical on the full sphere in $D$ as well.

## 4. The other two stationary lines give a contradiction

On $u^2+v^2=1$ write

```math
 F(u,v)=Q(uy+vx)/t=u^3-3buv^2+dv^3,\qquad d=Q(x)/t\ge0 .
```

The derivative in the direction $(-v,u)$ is

```math
3v\big(-(1+2b)u^2+duv+bv^2\big).
```

Besides $v=0$, there are two stationary lines. The quadratic in $u/v$ has negative root product $-b/(1+2b)$, so each root is real and nonzero and their signs differ.

Choose the negative root and orient the point as $u=-s<0,v>0$. Its equation gives $(1+3b)s^2=b-dsv\le b$. At either stationary line with $uv\ne0$, comparing the $y$ component of the square with the critical equation gives $F=(1+b)u-b/u$. Thus the value at our chosen point satisfies

```math
 t\ge T'=t\big(b/s-(1+b)s\big)
 \ge\frac{2t b^{3/2}}{\sqrt{1+3b}}>0 .
```

The lower bound uses the largest allowed $s$ because the expression decreases in $s$.

Write $c'=1-r$ for the charge corresponding to $T'$, with $r=6/(m'(m'+1))$. Then $T'=4r/\sqrt{1-r^2}$. To find a second constraint, project multiplication by $uy+vx$ to $\langle y,x\rangle$ and divide by $t$. Its matrix is

```math
\begin{pmatrix}
u&-bv\\
-bv&-bu+dv
\end{pmatrix}.
```

One eigenvalue is $F$ on $(u,v)$. The other is $(1+b)u$, by subtracting $F$ from the trace and using the stationary equation. The other eigenvector is tangent, so multiplication on it has no $a$ component. Its weight for the new Virasoro vector is therefore

```math
 h'=1-r-\frac{\sqrt{1-r^2}}2 t(1+b)s .
```

Squaring $1-h'$ and substituting $T's=t(b-(1+b)s^2)$ cancels the terms in $s^2$ and gives

```math
 (1-h')^2=r^2+(1-r^2)b(1+b)/6.
```

The upper bound $T'\le t$ gives $m'\ge5$. The lower bound and the formula for $T'$ give the remaining finite checks.

| $b$ | Lower bound on $T'^2$ | Possible $m'>5$ | Corresponding $(1-h')^2$ in order |
|---|---:|---|---|
| $1/3$ | $4/81$ | $6,7,8,9$ | $41/441,1793/21168,313/3888,19/243$ |
| $11/16$ | $1331/4704$ | $6$ | $47/224$ |

None of these fractions is a rational square. This contradicts rationality of $h'$ unless $m'=5$. Hence $T'=t$ and the positive solution of $b/s-(1+b)s=1$ is $s=b/(1+b)$.

Now use the positive root of the same quadratic. The negative root has squared ratio $(u/v)^2=b^2/(1+2b)$, so the root product gives squared ratio $1/(1+2b)$ on the other line. Thus $u^2=1/(2+2b)$ there. Using $F=(1+b)u-b/u$ again gives the square of the absolute critical value

```math
 T''^2=t^2(2b-1)^2(1+b)/2.
```

This is nonzero in both cases, so we can orient the point for a positive value. By Section 1 the number $36(16+T''^2)/T''^2$ must equal $m''^2(m''+1)^2$ for an integer $m''$. At $b=1/3$ we have $T''^2=4/81$, giving $11700$, between $108^2$ and $109^2$. At $b=11/16$ we have $T''^2=81/1024$, giving $65860/9$, which is not integral. This excludes both remaining cases and proves the proposition subject to the following calculation.

## 5. The vanishing product

Here is the product exclusion used in Section 3. Write $L_n=L^p_n$ temporarily, with central charge $c=4/5$. Let $x,w$ be weight-two vectors that are highest weight for these modes, of respective $p$-weights $h=2/3$ and $k=21/40$.

**A zero vector at level three.** Set

```math
 N=\left(L_{-1}^3-\frac{10}3 L_{-2}L_{-1}+\frac{10}9 L_{-3}\right)x .
```

The Virasoro commutator gives the following coefficients, with each entry acting on $x$.

| Input | $L_1$ coefficient of $L_{-1}^2$ | $L_1$ coefficient of $L_{-2}$ | $L_2$ coefficient of $L_{-1}$ |
|---|---:|---:|---:|
| $L_{-1}^3$ | $6(h+1)$ | $0$ | $18h+6$ |
| $L_{-2}L_{-1}$ | $3$ | $2h$ | $4(h+1)+c/2$ |
| $L_{-3}$ | $0$ | $4$ | $5$ |

Thus $L_1N=L_2N=0$ and $L_3N=0$ by the commutator of $L_1,L_2$. Moving the negative modes in $(N,N)$ to the other side gives zero. Positivity forces $N=0$.

**A matrix coefficient.** For any homogeneous descendant $u$ of $x$, let $H$ be its $p$-weight and $j$ its ambient weight. Grading gives

```math
 (w,Y(u,\xi)x)=C(u)\xi^{-j}
```

since $w,x$ both have ambient weight two. In particular $C(x)=(w,x^2)$. We claim that for $n\ge1$,

```math
 C(L_{-n}u)=(-1)^n(H+nh-k)\,C(u).
```

For $n=1$, pair the commutator

```math
 [L_0,Y(u,\xi)]=Y(L_0u,\xi)+\xi Y(L_{-1}u,\xi)
```

between $w$ and $x$. The left side contributes $(k-h)C(u)$. This gives the claimed coefficient without identifying $L_{-1}$ with the ambient translation. Pairing $[L_{-1},Y(u,\xi)]=Y(L_{-1}u,\xi)$ in the same way, using $L_1w=0$, gives

```math
 (w,Y(u,\xi)L_{-1}x)=(H+h-k)C(u)\xi^{-j-1}.
```

For $n\ge2$, the iterate form of the VOA Jacobi identity expands $Y(p_{(1-n)}u,\xi)$ as

```math
\sum_{\ell\ge0}(-1)^\ell\binom{1-n}{\ell}
\left(
 \xi^\ell p_{(1-n-\ell)}Y(u,\xi)
 -(-1)^{1-n}\xi^{1-n-\ell}Y(u,\xi)p_{(\ell)}
\right).
```

In the first term the mode on the left is $L_{-n-\ell}$, whose adjoint kills $w$. In the second term only $\ell=0,1$ survive on $x$. Their contributions to the coefficient of $\xi^{-j-n}$ are respectively $(-1)^n(H+h-k)C(u)$ and $(-1)^n(n-1)hC(u)$. This proves the claim.

With $q=k-2h$, the recursion now gives

```math
\begin{aligned}
 0=C(N)
 &=\left(q(q-1)(q-2)-\tfrac{10}3 q(3h+1-k)
       +\tfrac{10}9(k-4h)\right)C(x)\\
 &=k(k-2/3)(k-3)\,C(x).
\end{aligned}
```

At $k=21/40$ all three factors are nonzero. This proves $(w,x^2)=0$ and completes the proof.

## 6. A sharp overlap bound for a possible maximum

Let $e$ be a real charge-two stress tensor passing the second derivative test for a local maximum of $Q$ on the full unit sphere. For the $a$ in the proposition,

```math
 (e,a)\le\frac12,\qquad (e,a)=\frac12\quad\Longleftrightarrow\quad ez=z .
```

At equality $e$ is a saddle.

To see this, let $R_e$ denote multiplication by $e$. Along $e\cos\theta+v\sin\theta$ for any unit $v\perp e$, the cubic is

```math
2\cos^3\theta+3(ev,v)\cos\theta\sin^2\theta+Q(v)\sin^3\theta .
```

Here $(e^2,v)=0$ eliminates the remaining term. The first derivative at zero vanishes and the second is $6((ev,v)-1)$. Since $R_e e=2e$, the test is equivalent to positive semidefiniteness of

```math
 M=I-R_e+e\otimes e,\qquad (e\otimes e)v=(e,v)e .
```

Write $\lambda=(e,a)$ and $w=((e,y),(e,x))$. Both $e$ and $a$ are unit vectors. Equality $\lambda=1$ would imply $e=a$, which fails the test on $x$. Thus $\lambda<1$. On the ordered orthonormal triple $a,y,x$, the first diagonal entry of $M$ is $(1-\lambda)^2$, the remaining first row is $(\lambda-2)w$, and the lower block has trace $2-4\lambda+\|w\|^2$ since $y^2+x^2=4a$. Subtracting the contribution of the first row and column gives a positive semidefinite Schur complement. Its trace yields

```math
 0\le 2-4\lambda-\frac{3-2\lambda}{(1-\lambda)^2}\|w\|^2 .
```

The coefficient of $\|w\|^2$ being subtracted is positive. This proves the bound. At $\lambda=1/2$ we have $w=0$ and the lower block is positive semidefinite with trace zero. Hence $(Mx,x)=(My,y)=0$. Positivity on the full space forces $Mx=My=0$, so $ex=x$ and $ey=y$. This is $ez=z$. Conversely $ez=z$ gives both real equations and pairing $e$ with $x^2+y^2=4a$ gives $4\lambda=2$.

At equality the displayed cubic with $v=y$ is

```math
 2+t\theta^3+O(\theta^4).
```

The coefficient $t=\sqrt{2/3}$ is positive, so the value increases for small positive $\theta$ and decreases for small negative $\theta$. A true local maximum therefore has strict overlap below one half.

## 7. Check in the lattice example

The [order-three lattice example](PlaneSaddle.md#how-the-plane-arose) meets the hypotheses. Consider the plane of the triangle, with stress tensor $a$. In the two twisted sectors the plane energy is at most $1/9+2/3$ at ambient weight two. Among the invariant oscillator quadratics only $a$ has energy two, since the rotation on this plane has two opposite nontrivial eigencharacters. A single oscillator cannot be invariant.

The remaining energy-two states come from shortest lattice vectors in this plane. There are exactly six. The triangle and its negatives give six, and any two different shortest vectors have angle at least $60^\circ$ since their difference is a nonzero lattice vector. Thus the two rotation orbits supply exactly the two independent complex states $z,\bar z$ of the [triangle calculation](PlaneSaddle.md#a-triangle-gives-the-missing-cubic-term). Their real combinations $y=(z+\bar z)/\sqrt6$ and $x=(z-\bar z)/(i\sqrt6)$ span $D$. The products computed there give $Q(y\cos\theta+x\sin\theta)=t\cos(3\theta)$, verifying the maximum test. The original plane has $ez=z$, so its overlap is exactly one half.

## What remains open

The first missing step for the [general charge-24 problem](../ResearchPlan.md) is to produce $a$ with the stated internal charge and multiplicity. The test deliberately looks away from a local maximum of the full cubic, since even one energy-two direction perpendicular to $a$ rules out such a maximum at $a$. Detecting a nonzero trilinear pairing at energy one of some other stress tensor would suffice for a saddle but would give no calculation of the products in this proposition.

The proof uses positivity, the unitary Virasoro classification and the VOA identities in addition to the weight-two multiplication. It needs no lattice realization. It recovers the triangle's products and makes no claim to recover its individual lattice exponentials.

Run `python3 -B Classical/AxisMoments/triangle_algebra.py` from the repository root with assertions enabled. The [standard-library script](triangle_algebra.py) verifies the finite arithmetic, including the level-three coefficients and the two stationary lines. It does not test existence in a VOA.

[Licenses](../../LICENSING.md)
