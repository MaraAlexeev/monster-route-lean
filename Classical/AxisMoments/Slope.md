# One large derivative gives two perpendicular Ising axes

[Overview](README.md) · [Where the largest derivative occurs in the lattice example](LeechBoundary.md) · [Exact arithmetic](slope.py)

**Classical research draft for review · 11 December 2026.** AI-generated argument. We have a sufficient condition. Whether the hypotheses on the vertex operator algebra force the condition remains open.

Consider a strongly rational holomorphic vertex operator algebra $V$ of CFT type at central charge 24 with $V_1=0$. Assume a compact real form with a positive invariant inner product and vacuum norm one. Use the full real weight-two space $B$, product $xy=x_{(1)}y$ and multiplication operator $L_x$. Set

$$
 Q(x)=(x^2,x),\qquad M=\max_{\|x\|=1}Q(x).
$$

For a unit vector $x$, remove from its square the component parallel to $x$. The length left over is

$$
 a(x)=\|x^2-Q(x)x\|=\tfrac13\|\nabla_{\!S}Q(x)\|.
$$

Here the gradient is along the unit sphere. **If even one unit vector has $a(x)\ge 2.81$, then $V$ is Moonshine.** This leaves a little room for error. The absolute upper bound is $2\sqrt2$, about $2.82843$.

Why look at a derivative? A high point of the cubic can give one Ising axis. A steep slope gives two high points, one on either side after a change of sign. They are perpendicular. Near the largest possible slope, each is close to an Ising direction. A short list of allowed angles then forces the two Ising directions themselves to be perpendicular. [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) identifies $V$ from this pair. The [lattice construction](TriangleToMoonshine.md#where-three-independent-symmetries-come-from) then gives three independent commuting symmetries of order three.

There is also a spectral way to search. If for some unit $y$ the second largest eigenvalue of $L_y$ is at least $2.81$, take the plane of two leading eigenvectors. The odd cubic has a zero $x$ on its unit circle. Then $a(x)=\|x^2\|\ge(x^2,y)\ge2.81$.

## The sharp bound

At a maximum $p$ we have $p^2=Mp$, so $2p/M$ is a Virasoro vector of central charge $8/M^2$. The [unitary list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) starts at $1/2$ and then $7/10$. Hence $M\le4$. A positive critical value above $\sqrt{80/7}$ must equal 4.

We will use [Norton's inequality](PottsSquare.md#what-the-remainder-measures) $\|xy\|^2\le(x^2,y^2)$ and its consequence $\|v^2\|\le M\|v\|^2$. Indeed, maximize $\|v^2\|=N$ on the unit sphere. Differentiation gives $v(v^2)=N^2v$. With $y=v^2/N$, we get $N^2=\|vy\|^2\le NQ(y)$.

Fix a unit $x$ with $a=a(x)>0$. Put

$$
 b=Q(x),\qquad y=(x^2-bx)/a,\qquad
 u=(y+x)/\sqrt2,\qquad v=(y-x)/\sqrt2 .
$$

Both pairs are orthonormal. Write $h=(xy,y)$. Symmetry of the trilinear form gives

$$
\begin{aligned}
 C&=((u-v)^2,u+v)=2\sqrt2\,a,\\
 F&=Q(u)+Q(v)=(3a+Q(y))/\sqrt2,\\
 \Delta&=Q(u)-Q(v)=(b+3h)/\sqrt2 .
\end{aligned}
$$

Project $xy$ onto $x,y$ and apply Norton. This gives $bh+aQ(y)\ge a^2+h^2$. Since $h^2-bh=4h^2-(b+3h)h\ge-(b+3h)^2/16$, we have

$$
 F\ge C-\frac{\Delta^2}{4C}.
$$

For $H\ge M$ put $D=2H-F$. Then $0\le D\le4H$ and $|\Delta|\le D$, so

$$
 D-\frac{D^2}{4C}\le 2H-C. \tag{1}
$$

Take $H=M$. If $C\ge2M$, the left side is at least $D/2$. Hence $C=2M$ and both $u,v$ maximize $Q$. This proves $a\le M/\sqrt2$. In equality, $u^2=Mu$, $v^2=Mv$ give $Q(x)=0$. Substituting $x^2=ay$ gives $uv=0$.

In particular, when $a=2\sqrt2$ the two Ising vectors are

$$
 \frac{x^2}{8}+\frac{x}{\sqrt8},\qquad
 \frac{x^2}{8}-\frac{x}{\sqrt8}.
$$

Conversely the normalized difference of two orthogonal real Ising vectors gives equality. Their product vanishes by Norton.

## Two nearby axes

Suppose $a\ge2.81$. Then $C>7.947$. Use (1) with $H=4$. The function $D-D^2/(4\cdot7.947)$ exceeds $0.053$ at both ends of $[0.0535,16]$, hence throughout by concavity. This forces

$$
 8-Q(u)-Q(v)<0.0535.
$$

Each connected component of $\{Q>3.9465\}$ on the sphere contains a local maximum, by maximizing on its closure. The boundary is at the threshold since the sphere is locally connected. The unitary list makes this maximum a unit Ising direction $p$, so $p/2$ is an Ising vector. On $p^\perp$ the eigenvalues of $L_p$ belong to $\{0,1/8,1\}$ by the [Ising weights](Pair.md#2-a-positive-average-forces-that-row) and $V_1=0$.

For any unit $w$ at distance $d\le0.15$ from $p$, put $s=(w,p)=1-d^2/2$. Splitting off $sp$ gives

$$
 \begin{aligned}
 Q(w)&\le4s^3+3s(1-s^2)+4(1-s^2)^{3/2},\\
 4-Q(w)&\ge(3-3d^2/4-4d)d^2\ge2.38d^2 .
 \end{aligned}
$$

At $d=0.15$ this loss exceeds $0.0535$, so the entire component lies inside the cap. Apply this to $u,v$ to write

$$
 u=p+l,\quad v=q+m,\qquad r^2=\|l\|^2+\|m\|^2<0.15^2 .
$$

The directions $p,q$ are distinct since $\|u-v\|=\sqrt2$.

## Excluding every positive overlap

We keep track of the sum and the difference of the errors separately. Put

$$
 \alpha=(p,q),\quad z=l+m,\quad d=l-m,\quad Z=\|z\|,\quad T=\|d\|.
$$

Then $(p+q,z)=-\alpha-Z^2/2$ and $(p-q,d)=\alpha-T^2/2$. Expand $C$ using these identities and $p^2=4p,\ q^2=4q$. This gives

$$
\begin{aligned}
 8-C={}&4\alpha+2(pq,z)+2Z^2+4T^2\\
 &+((L_p+L_q)z,z)-4(pl,l)-4(qm,m)-(z,d^2).
\end{aligned}
$$

Subtract three times the orthogonal projection onto each axis from its multiplication operator. The resulting $A=L_p-3pp^t$ and $E=L_q-3qq^t$ are positive contractions. The discarded terms contribute at least $-3r^4$, since $(p,l)=-\|l\|^2/2$ and similarly for $q,m$.

Set $K=A+E-I,\ J=A-E$. Then $K^2+J^2\le I$ by $A^2\le A$ and $E^2\le E$. The three terms involving the contractions become

$$
\begin{aligned}
 -T^2-(Kd,d)-2(Jd,z)
 &\ge -T^2-T\sqrt{T^2+4Z^2}\\
 &\ge -3T^2-9Z^2/16 .
\end{aligned}
$$

The last inequality follows by squaring. Also $|(z,d^2)|\le4ZT^2$, $Z\le0.15\sqrt2$ and $3r^4\le0.03375(Z^2+T^2)$. Hence

$$
 8-C\ge 4\alpha+2(pq,z)+1.4Z^2 .
$$

Suppose $\alpha>0$. Write $pq=\gamma(p+q)+w$ with $w\perp p+q$ and $\gamma=4\alpha/(1+\alpha)$. Substitute the known value of $(p+q,z)$ and complete the square in $z$ to obtain

$$
 8-C\ge 4\alpha-2\gamma\alpha-
 \frac{\|pq\|^2-32\alpha^2/(1+\alpha)}{1.4-\gamma}. \tag{2}
$$

Here $\gamma<1.4$ in every case below. Let $\beta=(q,\tau_{p/2}q)$ for the Miyamoto involution of $p/2$. In the spectral decomposition of $q$ for $L_p$, the squared norms at $4$ and $1/8$ are $\alpha^2$ and $(1-\beta)/2$. The others occur at 0 and 1. Comparing the first moment $(q,L_pq)=4\alpha$ with the second gives

$$
 \|pq\|^2=4\alpha+12\alpha^2-\frac7{128}(1-\beta).
$$

By [Sakuma, Theorem 4.4](https://arxiv.org/pdf/math/0608709#page=14) and the [two-axis table](Pair.md#1-the-polynomial), the possible positive overlaps give

$$
 (256\alpha,256\beta)\in
 \{(32,256),(13,13),(4,4),(8,0),(4,32),(6,6),(5,13)\}.
$$

The least right side in (2) is $154007/2895360>0.053$, at $(4,32)$. This contradicts $C>7.947$. The table has no negative overlaps, so $p/2,q/2$ are perpendicular. This proves the criterion.

## A way to find a large derivative

Consider a differentiable path of real Virasoro vectors $e(s)$ through $e$ with unit tangent $t$. Suppose $c=2(e,e)\ge1$ and every eigenvalue of $L_e$ off the line of $e$ is at most 1. For a unit vector $x$ in $E=\ker(L_e-I)$, measure the first variation of its energy,

$$
 \mu=\left.\frac{d}{ds}(e(s)x,x)\right|_{s=0}=(t,x^2).
$$

Then $|\mu|\le2$, and **$|\mu|\ge1.992$ suffices for Moonshine**. In the [Leech example](LeechBoundary.md) the value 2 occurs at the transition from a local maximum to a saddle.

Indeed differentiation gives $et=t$, so $t\perp e$ and the charge is constant along the path. Write $T=(e(s)-e)/\delta$ for a normalized chord, with $\delta=\|e(s)-e\|$. The two Virasoro equations give

$$
 T^2=2(I-L_e)T/\delta,\qquad (e,T)=-\delta/2,\qquad (e,T^2)=1 .
$$

Thus $T^2\perp E$. By nonnegative Virasoro energies and the assumed upper bound, $L_e^2-L_e\le2P_e$ with $P_e$ the orthogonal projection onto the line of $e$. Hence

$$
 \|(I-L_e)T\|^2=(T,(L_e^2-L_e)T)\le\delta^2/c .
$$

In the limit, $t^2\perp E$ and $\|t^2\|\le2/\sqrt c$. We may assume $x\perp t$ by removing its component along $t$ and normalizing. This can only increase $|\mu|$, since $t^2\perp E$. If $x$ is parallel to $t$, $\mu=0$.

For perpendicular $x,t$ we can drop both their components from $x^2$ when pairing with $t^2$. Thus

$$
 \mu^2\le\|tx\|^2\le(t^2,x^2)\le
 \frac{2}{\sqrt c}\sqrt{a(x)^2-\mu^2},\qquad
 \mu^2+c\mu^4/4\le a(x)^2\le 8.
$$

The bounds follow. Equality $|\mu|=2$ requires $c=1$, $x\perp t$ already and $a(x)=2\sqrt2$.

## Scope and checks

The unresolved step is to force a large derivative in an unknown algebra. The argument uses positivity, unitary Virasoro theory, the finite list of Ising pair types and the existing two-Ising reconstruction theorem. It gives no lower bound of $2.81$ from the dimension alone. Independent AI checks addressed the estimates. Run `python3 -B Classical/AxisMoments/slope.py` from the repository root for the arithmetic. This is a classical draft, separate from the formal theorem.

[Licenses and reuse](../../LICENSING.md)
