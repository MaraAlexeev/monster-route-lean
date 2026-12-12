# A single spherical moment would suffice

[Counting axes](Count.md) · [Degree integral](RealDegree.md) · [Numerical checks](moment_bound.py)

**Classical argument for review · 11 December 2026.** This is an AI-generated sufficient condition under the [same VOA assumptions](Count.md) including a compact real form. Large even powers of the multiplication cubic give most of their integral near its highest peaks. Every peak above the stated threshold comes from a centered Ising axis or its negative. The local curvature is the same at every such peak. We bound the variation caused by the cubic term left over after matching curvature. Normalize the primary cubic by

```math
 T(v,v,v)=\frac{(v^2,v)}{b_*},\qquad b_*=\frac{23/12}{\sqrt{47/192}},\qquad v\in P,
```

and denote by $T_v$ the associated symmetric slice on $P$. Set $n=196882$, $p=25\,000\,000$, and use ordinary area in

```math
 M(V)=\int_{S(P)} T(v,v,v)^p\,dS(v).
```

**If $M(V)\ge M(V^\natural)/8$, then there are perpendicular real Ising vectors.** In particular the spherical moment of this one order would certify the quadratic criterion by recognition and the second moment of the Moonshine orbit. The comparison itself remains open. The exponent is far beyond the moments currently available from short diagrams.

## The peak and its quadratic part

By [the primary critical point formula](../Notes/HairCriticalForcing.md#1-put-every-proper-split-on-the-same-sphere) the positive unit critical values of the unnormalized primary cubic are

```math
 b(c)=\frac{2(1-c/12)}{\sqrt{(c/2)(1-c/24)}}
```

for stress charges $0<c<12$. This decreases, with $b(1/2)=b_*$, $b(7/10)<.85b_*$. Thus the normalized cubic is bounded by one in absolute value, and every local maximum above $0.95$ is a centered unit Ising axis $u$. For each unit $w$, the operator norm of the slice $T_w$ is at most one, by the same [maximizing-pair argument](RealDegree.md#2-a-single-polynomial-determines-the-count-after-rounding) as for the full cubic.

Write $W=u^\perp\subset P$, $z\in W$, $s=\|z\|$, $c=\sqrt{1-s^2}$ for the rest of this section. On the hemisphere about $u$ the area element is $dz/c$. We have

```math
 T(cu+z,cu+z,cu+z)=B(z)+C(z),\quad
 B=c^3+3c(z,Az),\quad A=T_u|_W,\quad C=T(z,z,z).
```

The three eigenvalues of $A$ are $-1/46,11/46,1/92$, with multiplicities $96255,4371,96256$. Indeed these are the primary Ising slice eigenvalues divided by $23/12$. Call the 4371-dimensional block the high block. On the cap $s\le r=.14$ put

```math
 I=\int_{s\le r} B(z)^p\,\frac{dz}{c}.
```

This positive number is independent of the candidate and the axis. We prove that a whole cap contributes between $I$ and $e^{7.4} I$. The lower bound follows immediately from pairing $z,-z$ and convexity.

## The cap estimate

Let $Q_W(z)\in W$ be the vector for $T(z,z,-)|_W$, so $C=(Q_W,z)$. For $0\le t\le1$, write $G_t=B+tC$, $Z_t=\int_{s\le r}G_t^p\,dz/c$. Expectations $E_t$ use this normalized density, with potential $V_t=-p\log G_t+\log c$ up to a constant. On this ball

```math
 .966<G_t\le1,\quad \|\nabla G_t\|<.683,\quad
 \|\nabla(C/G_t)\|\le3.22\|Q_W\|,\quad
 D^2 V_t\succeq p(1.39-.84t)I_W.                                      \tag{1}
```

At $t=0$ the Hessian bound improves to $2.70p$ on the orthogonal complement of the high block.

Here are details of the constants. The upper bound on $G_t$ follows by convexity in $t$ and reflection of $z$. Lower bound it by $.99^3-.066r^2-r^3$, since $c>.99$, $A\succeq-.022I_W$. Bound the gradient by $3r+3(.24)r^3/.99+6(.24)r+3r^2$. The quotient bound follows from $\nabla C=3Q_W$ and $|C|\le r\|Q_W\|$. For $-D^2 B$ a lower bound along unit vectors is

```math
 3(.99)-3r^2/.99-6a-3(.24)(5r^2/.99+r^4/.99^3)
```

with $a=.24$, or $a=.022$ for vectors orthogonal to the high block. This follows by twice differentiating $c^3+3c(z,Az)$. The bounds exceed $1.399$ and $2.707$ respectively. Use $\|D^2 C\|\le6r$, $G_t\le1$, and $D^2\log c\succeq-2I_W$ to obtain (1).

We first bound $A_0=E_0\|Q_W\|^2$. In an eigenbasis of $A$, label coordinates by $i$ and set $k_i=1.39$ on the high block, $2.70$ otherwise. The density at zero tilt is separately even. Integrating the diagonal Hessian bounds from $z_i=0$ gives $z_i\partial_i V_0\ge p k_i z_i^2$. The divergence theorem on $z_i$ and $z_i z_j^2$ times this density, whose outward boundary flux in direction $i$ is nonnegative, gives

```math
 E_0 z_i^2\le\frac1{p k_i},\qquad
 E_0 z_i^2 z_j^2\le\frac{1+2\mathbf1_{i=j}}{p^2 k_i k_j}.
```

For each $w\in W$, the slice $T_w$ has trace zero on each block of $A$ separately. Indeed its traces against $1,T_u,T_u^2$ vanish by the [first three mixed trace laws](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space), since $(u,w)=T(u,u,w)=0$. The axis entry also vanishes. Interpolate the block projectors on the three remaining eigenvalues. By blockwise rotational invariance of the density at $t=0$, its fourth moment tensor is the sum of the three pairings with common coefficient for a given pair of blocks. For equal blocks this uses $E_0 z_i^4=3 E_0 z_i^2 z_j^2$ for distinct indices in that block. The pairing internal to both slices drops out by these block traces. Thus

```math
 A_0\le \frac2{p^2}\sum_{i,j,k\in W}\frac{T_{ijk}^2}{k_i k_j}
       <\frac{17\,700\,000}{p^2}.
```

Indeed, each unit slice on the full primary space has squared norm $(13858/3)/b_*^2<308$. Apply $2/(k_i k_j)\le k_i^{-2}+k_j^{-2}$ and interchange $i,j$. The resulting bound on $p^2 A_0$ is $616(4371/1.39^2+192511/2.70^2)<17\,700\,000$.

Write $A_t=E_t\|Q_W\|^2$, $K_t=1.39-.84t$. Apply the [Brascamp–Lieb variance bound on a convex body, Theorem 3.8](https://www.imo.universite-paris-saclay.fr/~cyril.letrouit/teaching/Peccot1et2.pdf#page=24), namely $\operatorname{Var}_t(g)\le E_t\|\nabla g\|^2/(p K_t)$. Since $\|\nabla\|Q_W\|^2\|\le4r\|Q_W\|$, Cauchy–Schwarz gives

```math
 A'_t=p\operatorname{Cov}_t(\|Q_W\|^2,C/G_t)\le\frac{4r(3.22)}{K_t}A_t,
 \qquad
 (\log Z_t)''\le p^2\operatorname{Var}_t(C/G_t)\le\frac{p(3.22)^2}{K_t} A_t .
```

The omitted term in the second derivative is $-p E_t[(C/G_t)^2]$. Integrating the first inequality gives $A_t\le A_0(1-.61t)^{-2.2}$. As $Z'_0=0$ by parity,

```math
 \log(Z_1/I)\le
 \frac{17\,700\,000(3.22)^2}{1.39p}
 \int_0^1(1-t)(1-.61t)^{-3.2}\,dt < 7.4 .
```

The integral equals $((.39)^{-1.2}-1-.61(1.2))/(.61^2(2.2)(1.2))<1.4$.

## Tail and comparison

The caps $s\le r$ at all positive and negative peaks are disjoint. Indeed the [pair table](Pair.md#1-the-polynomial) bounds the absolute inner product between distinct centered unit axes by $80/752$, whereas two caps with a common point would give an inner product at least $1-2r^2$. Opposite points have disjoint caps as well. As in [the boundary argument](RealDegree.md#1-the-separation-on-the-boundary-is-sharp), every point with cubic above $0.95$ lies within $s<.4$ of some positive peak, because the maximum at the boundary of that larger cap is at most $.84^{3/2}+.72\sqrt{.84}(.4)^2+(.4)^3<.95$. Use oddness for the negative peaks. If no axes exist, define $I$ using the displayed block spectrum as a model integral. Only the estimate away from all caps is needed in that case.

Let $v_n$ be the unit ball volume in $W$. On $s\le .05$, $B\ge1-1.57s^2\ge e^{-1.6s^2}$, whence $I\ge v_n(.05)^n e^{-100000}$. Away from the larger caps, the entire contribution is at most $(n+1)v_{n+1}(.95)^p<I$, using $v_{n+1}\le2v_n$.

For $r\le s\le .4$, the cubic remains positive and is bounded above by $1-h(s)$, where $h(s)=s^2(.78-s-.4s^2)$. Use $(1-s^2)^{3/2}\le1-1.5s^2+.4s^4$ on this interval, obtained by squaring. The quantity $s^{n-1}e^{-p h(s)}$ decreases there, since $s h'(s)=s^2(1.56-3s-1.6s^2)$ has minimum at an endpoint and exceeds $n/p$ at both. Hence each annulus contributes at most $2n v_n r^{n-1}e^{-.632p r^2}< I$, using $h(r)>.632r^2$. For the last inequality, the log ratio is bounded above by $\log(2n/r)+n\log(2.8)+100000-.632p r^2<-6900$.

Together these estimates give

```math
 2NI\le M(V)\le [1+2N(e^{7.4}+1)] I.
```

The [bound on the number of axes](Count.md) in the absence of a perpendicular pair and the [reference orbit size](AQuestionAboutAxes.md#1-why-degree-five-is-a-natural-stopping-point-for-interpolation) give $M(V)/M(V^\natural)<0.122<1/8$. This proves the asserted test. Integrating the ordinary monomials on the sphere expresses the moment as a single weighted sum of cubic contractions. We have no proof that every candidate meets the lower bound on that sum.

[Licenses](../../LICENSING.md)
