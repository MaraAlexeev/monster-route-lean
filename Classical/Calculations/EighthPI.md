# A second global pass, between the three phases of the cubic

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for independent review, 15 December. Assume the positive invariant real table and the four mixed traces as in [SeventhPI](SeventhPI.md). Most of the argument uses only Norton, a unit and a mild condition on one stress. The ambient check on the 2A example uses the stated fusion rules.

**Recommendation.** Compare two path problems on the same table. The old one measures the height $\tau$ of a real square on an antipodal path. The new one measures the height $\sigma$ of the real part of the cubic on a complex path between different real phases. Then
$$
 \boxed{1/\sqrt3<\sigma\le\tau.}
$$
Equality forces three nonzero stress pieces. If there is no such split, the second pass gives a complex $z$ with
$$
 z^2=\bar z,\qquad m=\|z\|^2=1/\sigma^2<3,\qquad
 \operatorname{sing}(L_z)=(\beta,1,\le1/2,\ldots,\le1/2),\qquad \beta>1.
$$
This is a *global* selection. All real stationary directions, even continuous families, are excluded from the selected point. Also $|(z,z)|>\|z\|^2/10$ by a joint test in §5a. Section 6 gives an exact strict control, with $\sigma^2=2560/349$ and $\tau^2=52/7$ inside the 2A algebra. Its complex saddle still passes the full transverse index test. I cannot exclude the two obstructions simultaneously on a table without any split.

## 1. Paths between real phases

Write $j=\omega/2$ for the unit, $f(v)=(v^2,v)$, and $\zeta=\exp(2\pi i/3)$. Extend the product and parentheses complex bilinearly. Norm and adjoint on the complexification are Hermitian. On its unit sphere put $F=\operatorname{Re} f$. The three real phases are the disjoint spheres $R_i=\zeta^i S(B)$ for $0\le i\le2$. Define $\sigma$ as the largest possible minimum of $F$ along a path with endpoints on two different $R_i$. Either pair gives the same value by symmetry.

This maximum is attained. Indeed take nested compact superlevels approaching the supremum. In each, take the image of a connecting path between the same two phases. A subsequence converges in the Hausdorff metric to a compact connected subset of the limiting superlevel meeting both phases. The containing component is path connected since the superlevel is semialgebraic.

Take complementary nonzero idempotents $a,b$ with $a+b=j$. Such a pair comes from any stationary line of the primary cubic. The arc
$$
 \cos(t)\,a/\|a\|+\zeta\sin(t)\,b/\|b\|,\qquad 0\le t\le\pi/2,
$$
has a unique minimum $1/\|j\|$ at $(a+\zeta b)/\|j\|$. This is a critical point of $F$ with positive second derivative along the arc. For a transverse real eigenvector of $L_a$ of eigenvalue $h$, multiplication by $a+\zeta b$ acts by $h+\zeta(1-h)$. Its modulus exceeds $1/2$ unless $h=1/2$. Thus any such transverse $h\ne1/2$ gives a second positive direction of the Hessian, as verified in §2. It exists in the full table. Indeed if every transverse $h=1/2$, the trace of $L_a$ would give $\|a\|^2=3/2$ and $\operatorname{tr} L_a^2=1+196882/4$, in contradiction to $4620\|a\|^2+20336\|a\|^4$. Here the full second trace has $5084(a,\omega)^2=20336\|a\|^4$. Bypassing the minimum in the two positive directions proves $\sigma>1/\sqrt3$.

## 2. A critical point away from all three real spheres

At a positive critical point $q$ of the sphere function with $F(q)=c$, differentiation gives $q^2=c\bar q$. Put $z=q/c$ and $H=L_z$. The sphere Hessian on real tangent vectors $h$ divided by $3c$ is
$$
 2\operatorname{Re}(z,h^2)-\|h\|^2 .
$$
On the underlying real space the operator $h\mapsto\overline{Hh}$ is self-adjoint, anticommutes with $i$, and squares to $H^*H$. Thus every singular value above $1/2$ contributes one positive real direction, with multiplicity, before removing the one radial direction $z$. This also proves the assertion on the arc.

We need a point at level $\sigma$ **off** all $R_i$ with at most one positive tangent direction. Here is why real critical points cannot account for the pass.

Take an attaining path and cut to a segment whose endpoints are in distinct real phases and whose interior avoids all three. This is possible by taking the first visit to a different phase and then the last visit to the initial phase. At a real critical endpoint, rotate so that it belongs to $R_0$. Nearby points are $\sqrt{1-s^2}\,u+i s v$ with real unit $u,v$. Their height is
$$
 (1-s^2)^{3/2} f(u)-3s^2\sqrt{1-s^2}(u,v^2).
$$
At the endpoint $u$ is a positive multiple of an idempotent, so $L_u\ge0$ by Norton. Uniformly for nearby $u$ and all $v$, the derivative in $s^2$ is strictly negative near zero. Every sufficiently close interior point therefore joins a real point of **strictly higher** height by decreasing $s$. At a regular real endpoint of the limiting level, the same local connection above the level follows in a regular coordinate chart since the gradient is real there. Endpoints already above the level require only continuity.

For detail on bypassing, any regular point of $F=\sigma$ has arbitrarily small neighborhoods where $F>\sigma$ is path connected and dense in $F\ge\sigma$. A critical point with at least two positive directions has the same property. Split off these directions by the implicit function theorem and the positive quadratic normal form with parameters, obtaining $F-\sigma=r_1^2+r_2^2+g(w)$. Use a small disk in $r$ and a still smaller ball in $w$ so that an outer annulus stays strictly above the level. Increasing the radius connects to it, and the annulus is connected. Density is relative to the closed superlevel. This argument does not assume a nonsingular remaining Hessian.

If every off-phase critical point at the level had two positive directions, cover a compact interior subarc by a chain of these neighborhoods and open sets strictly above the level. Consecutive overlaps contain points strictly above the level by density at the common path point. Include the endpoint neighborhoods just described, cutting close enough to use them. At a critical endpoint one can start from an interior path point in the overlap and decrease $s$ slightly to obtain the required strict point there, then continue decreasing to the phase. This constructs a connecting path strictly above $\sigma$, a contradiction. The same argument applies to **any** attaining path.

Accordingly there is an off-phase $z$ with $z^2=\bar z$ and at most two singular values of $H$ above $1/2$. Its real and imaginary parts are independent. Indeed if $q$ lies on a phased real line, the equation $q^2=c\bar q$ forces that line to be one of the $R_i$ up to sign.

## 3. What this forces on the real table

Write $z=x+i y$, $w=z\bar z$, $g=(x^2,y^2)-\|xy\|^2$. Thus
$$
 x^2-y^2=x,\quad xy=-y/2,\quad (w,j)=m,\quad \|w\|^2=m+4g.
$$
The three real vectors $j-4\operatorname{Re}(\zeta^i z)$ have the **same square** $j+8w$, since $2(\operatorname{Re}(\zeta^i z))^2=w+\operatorname{Re}(\zeta^i z)$. Their sum is $3j$.

On $x,y$, in that order as a possibly nonorthonormal basis, the bilinear form of $L_w-I$ and the Hermitian form of $H^*H-I$ have matrices
$$
 2g I_2,\qquad g\begin{pmatrix}1&i\\-i&1\end{pmatrix}.
$$
Indeed $(w,x)=\|x\|^2-\|y\|^2$, $(w,y)=-2(x,y)$ and $H^*H=L_x^2+L_y^2+i[L_x,L_y]$. The commutator has $(x,[L_x,L_y]y)=g$. Also $H^*H z=z$. If $g>0$ the singular spectrum claimed in the introduction follows, with a simple largest value $\beta>1$ and a simple value one.

If $g=0$, $[L_x,L_y]=0$ by the fourth trace. Then $wz=z$ by commutation and $z^2=\bar z$. Moreover $[L_z,L_w]=0$ by applying transport to $[L_z,L_{\bar z}]$, since $[L_{z^2},L_{\bar z}]=0$. Hence $w^2=w$. As $\|w\|^2=m<3$, $j-w$ is a nonzero complementary idempotent. The endpoint with unit $w$ contains $x,y$ and splits by [CommutingRank](CommutingRank.md). This is three pieces.

Put $\tau=\max_{\|b\|=1}\lambda_2(L_b)$ as in [Antipodal](Antipodal.md). The largest eigenvalue of the Gram matrix of $x,y$ is at most $m$. Testing the plane at $w/\|w\|$ proves
$$
 \boxed{\tau\ge\frac{1+2g/m}{\sqrt{m+4g}}\ge\sigma},\qquad
 \tau^2m-1\ge\frac{4g^2}{m(m+4g)} .
$$
The second inequality of the box is strict whenever $g>0$. In fact the calculation applies to every positive critical point of $F$ off the three phases, using its height in place of $\sigma$. All positive critical points above $\tau$ therefore belong to real phases. In the other direction, two perpendicular global peaks of value $M$ give $\sigma=\tau=M/\sqrt2$ by the arc in §1 applied to their idempotents and the [slope bound](../OneDirection/PairRoute.md). This converse requires peaks.

## 4. A real lower bound, and an exact test for sharpness

For a real unit $v$ put
$$
 q=\max(0,\min\{f(v),\lambda_2(L_v)\}),\qquad
 J(v)=\frac{2q^{3/2}}{\sqrt{3q+f(v)}}\quad(q>0),
$$
and put $J(v)=0$ otherwise. It is continuous since $J\le q$. For $q>0$ there is a real plane through $v$ on whose unit circle $h=(u^2,v)\ge q$. Indeed the form $L_v-qI$ is nonnegative at $v$ and has a two-dimensional nonnegative subspace. If $v$ belongs to that subspace we are done, otherwise choose a line in it orthogonal to $v$ for the form. Use a semicircle from $v$ to $-v$. Lift it to
$$
 -a v+i\sqrt{1-a^2}\,u,\qquad a^2=h/(3h+f(v)).
$$
At either end $a=1/2$. The endpoints are the two nonreal phases of $v$, and the height is $2h^{3/2}/\sqrt{3h+f(v)}$, increasing in $h$. Thus $\sigma\ge\max J$.

For the real antipodal saddle $x_0$ of [SeventhPI](SeventhPI.md) write $p=x_0^2$, $u_0=\tau^2$, $\delta=(p^2,p)-u_0^2$. At $v=p/\tau$ we have $\lambda_2(L_v)=\tau$ and $f(v)=\tau+\delta/\tau^3$. Hence
$$
 \boxed{\frac{\tau}{\sqrt{1+\delta/(4\tau^4)}}\le\max J\le\sigma\le\tau.}
$$
In particular both obstructions must be small together in the precise sense $4g^2/[m(m+4g)]\le\delta/(4\tau^4)$.

**Sharpness test.** We have $\max J=\sigma$ if and only if *some* critical point selected as in §2 at this level satisfies
$$
 \min_i\|\operatorname{Re}(\zeta^i z)\|^2\le m/4.
$$
Indeed if $J$ attains $\sigma$, the lifted path is optimal. By §2 an off-phase critical point of the indicated index lies on it at height $\sigma$. There $h=q\le f(v)$, so $a^2\le1/4$. Conversely rotate so that $l=\|x\|\le\sqrt m/2$. Then $v=-x/l$ satisfies
$$
 L_v y=y/(2l),\qquad f(v)=(m-3l^2)/(2l^3)\ge 1/(2l).
$$
The form $L_v-I/(2l)$ is nonnegative on $v,y$ and their span, since it kills $y$. Thus $q\ge 1/(2l)$, whose substitution in $J$ already gives $1/\sqrt m=\sigma$.

Equivalently $\max J<\sigma$ precisely when every selected $\alpha=(z,z)/m$ lies **strictly inside** the complex triangle with vertices $1,\zeta,\zeta^2$. Indeed $\|\operatorname{Re}(\zeta^i z)\|^2/m=(1+\operatorname{Re}(\zeta^{2i}\alpha))/2$. The test separates a real variational problem from a possible extra complex obstruction.

## 5. A limit on the triangle and a vector transport test

The spectral gap bounds how far inside the triangle the solution can be. For $|\alpha|<1$ put
$$
 d^2=1-|\alpha|^2,\quad e=z/\sqrt m,\quad
 b=(\bar e-\bar\alpha e)/d,\quad
 A=(b,Hb)=\frac{\alpha-\bar\alpha^2}{d^2}.
$$
Here $d>0$ by independence and $b$ is a Hermitian unit vector perpendicular to $e$. The expression for $A$ follows from $H e=\bar e$ and $(w,\bar z)=(z,z)$. The three side factors give
$$
 1-|A|^2=\frac{1-3|\alpha|^2+2\operatorname{Re}\alpha^3}{d^4}
 =\frac{\prod_{i=0}^2(1+2\operatorname{Re}(\zeta^i\alpha))}{d^4}.
$$
In particular $|A|<1$ in the triangle interior.

Assume $g>0$. Let $p$ be the squared length of the projection of $b$ to the leading right singular line of $H$. Real self-adjoint diagonalization as in §2 supplies a complex orthonormal basis of vectors $u$ with $Hu=\rho\bar u$, $\rho\ge0$. Thus $|A|\ge\beta p-(1-p)/2$. On the other hand $HH^*\bar e=\bar e$, so
$$
 \frac9{16}(1-p)\le\|(H^*H-I)b\|^2
 =\frac{\|[H^*,H]\bar e\|^2}{d^2}
 \le\frac{32g}{d^2}.
$$
Indeed $[H^*,H]=2i[L_x,L_y]$ and $\|[L_x,L_y]\|_{\rm op}^2\le8g$ by Cauchy on the exterior pairing and the [six-point bound](SectionalGaps.md). Hence
$$
 \boxed{(1-|A|)d^2\le(256/3)g.}
$$
So with the real defect tending to zero, the complex obstruction cannot stay in a compact subset of the open triangle. This estimate does not exclude its boundary.

There is also an exact joint constraint in the commutator space. Use complex bilinear extension of $W,T,\Pi$ as in [GlobalSeven](GlobalSeven.md). Write $Z=W_z\bar z=[H,H^*]/\sqrt{564}$, $M_z=W_z W_z^t$ with **bilinear** transpose, and $t=(z,j)/3$. Then
$$
 T_z Z=W_z w,\qquad (T_z^2+T_{\bar z}+M_z)Z=0 .
$$
The first equality is transport. Applying it again gives $T_z^2 Z=W_{\bar z}w+W_z(zw)$. Now $W_{\bar z}w=-T_{\bar z}Z$ and $W_z^t Z=\bar z^2-zw=z-zw$. Adding the two bilinear polarizations of [UniformMean (2)](UniformMean.md) gives
$$
 564\Pi[H^3,H^*]=(12(z,z)+864t^2)[H,H^*]+216t\,T_z[H,H^*].
$$
Indeed the surviving operator terms besides the displayed ones are $12(T_{z^2}+T_z^2+M_z)Z=0$, and $H^2[H,H^*]+H[H,H^*]H+[H,H^*]H^2=[H^3,H^*]$. This last test uses those additional identities. The two-pass theorem through §4 is independent of them.

## 5a. The selected complex vector cannot be isotropic

Here is a joint test using the singular gap and ordinary Norton on three directions. For **every** off-phase solution in §2 at height $\sigma$ with at most one positive tangent direction, I obtain
$$
 \boxed{\displaystyle |(z,z)|>\|z\|^2/10.}
$$
In this section only, rescale the product by $\sqrt m$ and $z$ by $1/\sqrt m$. The new $z$ has unit norm and still satisfies $z^2=\bar z$, with $H=L_z$ unchanged. The new real cubic has maximum at most $4\sqrt m<4\sqrt3$. All products in this argument use the new normalization. Write $w=z\bar z$, $r=|\alpha|=|(z,z)|$, $d^2=1-r^2$, and suppose $r\le1/10$.

After choosing an orthonormal real basis $u,v$ of the real plane and an angle $\theta$, write
$$
 z=e^{i\theta}(p u+i q v),\qquad
 p^2=(1+r)/2,\qquad q^2=(1-r)/2,\qquad 2pq=d .
$$
Let $\epsilon=(u^2,v^2)-\|uv\|^2\ge0$ in this normalization. Put $b=(\bar z-\bar\alpha z)/d$, and let $N$ be the component of $w$ perpendicular to $u,v$. The orthonormal vectors $z,b$ have
$$
 H z=\bar z,\qquad H b=A\bar b+N/d,\qquad
 A=(\alpha-\bar\alpha^2)/d^2,\qquad
 B^2:=\|N/d\|^2=1+\epsilon-|A|^2 .
$$
Indeed $H\bar z=w$ and $\|w\|^2=1+d^2\epsilon$. In particular $|A|\le r/(1-r)\le1/9$ and $B^2\ge80/81+\epsilon$. Define $n=N/(Bd)$.

The three-by-three bilinear compression of $H$ to $z,b,n$ is
$$
 \begin{pmatrix}1&0&0\\0&A&B\\0&B&C\end{pmatrix},\qquad C=(z,n^2).
$$
This is restriction followed by orthogonal projection to the conjugate three-space. Its smallest singular value is at most $1/2$ by §2. The last block has largest singular value at least $B>1/2$, so the determinant of its Hermitian square minus $I/4$ is nonpositive. Replacing $A,C$ by their absolute values only decreases that determinant, since the cross term in $|AC-B^2|^2$ is then smallest. For the resulting real symmetric block the lower eigenvalue is therefore at least $-1/2$. Hence
$$
 (|A|+1/2)(|C|+1/2)\ge B^2.
$$
Write $h=((n^2,u),(n^2,v))$ and $l=\|h\|$. Since $|C|\le p l$ and $p<3/4$,
$$
 l\ge \frac43\left(\frac{18}{11}(80/81+\epsilon)-1/2\right)
      >1.47+2.16\epsilon .
$$

Here is why such a large coupling to the normal is impossible. Put $a=(u^2,u)$, $b_1=(u^2,v)$, $c_1=(v^2,u)$ and $a'=(v^2,v)$. From $(pu+iqv)^2=e^{-3i\theta}(pu-iqv)$, writing $e^{-3i\theta}=R+iS$, one gets
$$
 b_1=S/(2q),\qquad c_1=-R/(2p),\qquad
 (a+c_1,b_1+a')=\left(rR/(2p^3),\,rS/(2q^3)\right).
$$
The normal parts of $u^2,v^2,uv$ are respectively $P n,Q n,0$ with $P=Bq/p,\ Q=Bp/q$. These follow by taking the sum and difference in the equation for $w$ and the rotated square. In particular $P+Q=2B/d$, $Q-P=2Br/d$. Using $q>2/3$ yields $\|(b_1,c_1)\|\le3/4$ and $\|(a+c_1,b_1+a')\|<0.18$.

Take the exterior pairings of $u\wedge v$ with $u\wedge n$ and $v\wedge n$ respectively. Their two values are
$$
 P h_2+(Q-P)b_1,\qquad -Q h_1+(Q-P)c_1 .
$$
For example the first is $(u^2,vn)-(un,uv)$. The length of the pair is at least
$$
 P l-(Q-P)\|(b_1,c_1)\|
 >B(1.16+1.94\epsilon),
$$
by $q/p>0.9,\ d>0.99$. This is positive, so $\epsilon=0$ is already impossible by exterior Cauchy. Otherwise the sum of the Norton gaps of $u,n$ and $v,n$ must be at least $B^2(1.16+1.94\epsilon)^2/\epsilon$. On the other hand
$$
 \|un\|^2+\|vn\|^2\ge P^2+Q^2+l^2
$$
by retaining the projections to the three real directions alone. Thus
$$
 \begin{aligned}
 f(n)&\ge\frac d{2B}
 \left(2B^2+l^2-0.18l+
          \frac{B^2(1.16+1.94\epsilon)^2}{\epsilon}\right)\\
 &>0.495\left(2.8(1.29+2.16\epsilon)
                  +0.99(1.16+1.94\epsilon)^2/\epsilon\right)\\
 &>0.495(8+9.6\epsilon+1.32/\epsilon)>7.
 \end{aligned}
$$
The second line uses $l^2-0.18l\ge(l-0.18)^2$, arithmetic and geometric means on the first two terms after dividing by $B$, and $B>0.99$. This contradicts $4\sqrt3<7$. All decimals are exact rationals. The test excludes a neighborhood of the center of the triangle. It leaves a substantial region of its interior.

### The same discrepancy in both tests, at any angle

Continue with the scaled product, now dropping $r\le1/10$ and assuming $B>0$. Put $t=(a+c_1,b_1+a')$, $k=h+t$ and $E=C+\bar A$. Direct substitution of $R,S$ gives
$$
 E=e^{i\theta}(p k_1+i q k_2),\qquad
 \mathcal R(u,v;u,n)=P k_2,\qquad
 \mathcal R(u,v;v,n)=-Q k_1 ,
$$
where $\mathcal R(a,b;c,d)=(ac,bd)-(ad,bc)$. In fact $e^{i\theta}(p t_1+i q t_2)=\bar A$ and $(Q-P)(b_1,c_1)=(P t_2,-Q t_1)$. Thus the two real tests measure exactly the deviation of the compressed block from
$$
 \begin{pmatrix}A&B\\ B&-\bar A\end{pmatrix},
$$
whose Hermitian square is $(1+\epsilon)I$. For an even stronger singular test let $D$ be the squared norm of the component of $Hn$ outside the complexification of $\langle u,v,n\rangle$. Restrict the domain to those three directions but **keep the entire image**. In the Hermitian square the last diagonal entry increases by $D$ and nothing else changes, since $Hz,Hb$ are already in the three-space. With $\Delta=3/4+\epsilon$ the determinant test on the last two coordinates is then
$$
 \Delta^2-2\Delta\operatorname{Re}(AE)+(|A|^2-1/4)|E|^2+\Delta D\le0 .
$$
The first diagonal entry after subtracting $1/4$ is $\Delta>0$ and the domain contains a direction with singular ratio at most $1/2$, justifying this sign. Factoring the lower bound obtained by $\operatorname{Re}(AE)\le|A||E|$ gives
$$
 |E|\ge \frac{\Delta}{|A|+1/2}.
$$
In particular when $B>0$ the exterior pairings cannot both vanish. For $\epsilon>0$ their joint cost, without reducing to a trace, gives the matrix inequality
$$
 \begin{pmatrix}
 P f(n)+a h_1+b_1 h_2-P^2 & b_1 h_1+c_1 h_2\\
 b_1 h_1+c_1 h_2 & Q f(n)+c_1 h_1+a' h_2-Q^2
 \end{pmatrix}
 \ \succeq\ h h^t+G+\epsilon^{-1}d_0d_0^t,\qquad
 d_0=(P k_2,-Q k_1)^t .
$$
Here $G$ is the Gram matrix of the components of $un,vn$ outside the same three-space, so $D=p^2 G_{11}+q^2 G_{22}$. This follows by taking the Schur complement of $u\wedge v$ in the exterior Gram matrix on the three pairs. The same $h+t$ and the same nonnegative discarded norm enter both tests, giving a way to retain their directional constraints.

### When the two-dimensional subalgebra already suffices

Return to the original product. Let $c_*$ be the least sum of the charges of two nonzero perpendicular stresses. This minimum exists by compactness and the charge lower bound, and a complementary pair gives $c_*\le24$. The two passes give
$$
 \sqrt{8/c_*}\le\sigma\le\tau.
$$
Indeed the arc of §1 works equally well with idempotents $a,b$ from any such pair, replacing $j$ by $a+b$ in the value of the minimum.

The first inequality is equality exactly when some selected critical point of §2 has $g=0$. At such a point the normal $N$ above vanishes. Otherwise the two exterior pairings vanish by $g=0$, forcing $E=0$ by the joint test, contrary to the singular bound. Thus the real span of $x,y$ is closed under products by the equations of §3. Conversely, closure makes this a two-dimensional algebra with unit the orthogonal projection of $j$, hence a direct sum of two orthogonal idempotent lines by the quadratic relation. Such a plane has zero gap. In its idempotent basis the coefficients solving $z^2=\bar z$ are cube roots of unity or zero. Independence requires two different nonzero roots, so the pair of stresses has charge sum $8m$, proving equality. In the other direction, equality makes the arc for a minimizing pair optimal, and its sole bottleneck is the phase solution on those two lines.

In this case $c_*<24$ by §1. Also every transverse joint pair $h,k$ of eigenvalues of $L_a,L_b$ has
$$
 h^2-hk+k^2\le1/4
$$
because $L_a,L_b$ commute by Norton equality and the third singular value on the optimal arc is at most $1/2$. Thus on the endpoint of $a+b$, every direction orthogonal to $a,b$ has $h=k=1/2$. These conclusions use optimality of the individual arc, which is not guaranteed even for a pair of least charge sum.

## 6. Control that rules out a shortcut

The genuine 2A example gives a strict separation for the two global problems **on its own algebra**. Let $e,b$ be orthogonal Ising and tricritical stresses and $X$ the real unit joint vector in [Tricritical](Tricritical.md), so
$$
 eX=X/2,\quad bX=3X/2,\quad X^2=2e+(30/7)b .
$$
On $S=\langle e,b,X\rangle$ the unit is $j'=(e+b)/2$, of squared norm $3/20$. I obtain
$$
 \boxed{\max J=\sigma=\sqrt{2560/349}<\tau=\sqrt{52/7}.}
$$
Here the two heights and $J$ are computed on $S$. The real value is as in [SeventhPI §3](SeventhPI.md). Indeed $X(X^2)=(52/7)X$ supplies the lower bound. Every top two-plane meets the real primary plane of $S$, whose unit squares have constant squared norm $52/7$ by the multiplication below.

For the complex value the arc of §1 on $e/2,b/2$ admits a bypass since $e/2$ acts by $1/4$ on $X$. Thus $\sigma>\sqrt{20/3}$. By §2 there must be an off-phase $z$ in $S_{\mathbb C}$ with $z^2=\bar z$ and $m<3/20$. Here is a direct classification in this range.

Put $k=\sqrt{20/3}$, $u=kj'$, $d=4/\sqrt{21}$, and $Y=(X^2-k u)/d$. These make $u,X,Y$ orthonormal, $Y^2=ku-dY$, $XY=dX$. With $E_\pm=(-Y\pm iX)/\sqrt2$, $D=\sqrt2d$, one has $E_\pm^2=D E_\mp$, $E_+E_-=ku$. Write $z=t u+a E_++b' E_-$ and abbreviate $b'$ to $b_0$. Then
$$
 k(t^2+2ab_0)=\bar t,\qquad 2kt a+D b_0^2=\bar b_0,\qquad
 2kt b_0+D a^2=\bar a .
$$
If one of $a,b_0$ vanishes, the other either vanishes or has squared norm $1/D^2>3/20$. If $|a|=|b_0|\ne0$, the primary part is a complex multiple of a real vector $r$. Its square then lies in $\langle u,r\rangle_{\mathbb C}$ by the equation. This real unital two-space splits into two orthogonal idempotent lines by diagonalizing the quadratic of $r$. A non-phase-real solution has both coefficients of modulus one in that idempotent basis and hence $m=3/20$. This excludes this case too.

Set $P=|a|^2|b_0|^2$, $L=|a|^2+|b_0|^2$, $s=|t|^2$, $B=2kt ab_0=s-kt^3$, and $q=D^2/(8k^2)=1/35$. We now have $sP>0$ and two distinct positive numbers $|a|^2,|b_0|^2$. They are roots of
$$
 D^2 r^3-r^2+2r\operatorname{Re} B-|B|^2=0
$$
since $D a^3=|a|^2-B$ and likewise for $b_0$. The third root is $4k^2s/D^2$ by the product. Comparing coefficients gives
$$
 1-4k^2s=D^2 L,\qquad 2\operatorname{Re} B=D^2P+4k^2sL .
$$
Multiplying the two equations for $D a^3,D b_0^3$ also gives
$$
 -(1+q)B^3+(s+L)B^2-(sL+P)B+sP=0 .
$$
If $B$ is nonreal, the roots are $B,\bar B,1/(4k^2(1+q))$, again by the product. Comparing pair sums gives $sL+P=4k^2(1+q)sP+2\operatorname{Re} B/(4k^2)$. Thus $4k^2(1+q)s=1-2q$, giving $s=11/320$ and $L=7/128$. But $4k^2P=s+k^2s^2-2k\operatorname{Re}(t^3)$, so
$$
 P=(4k^2sL-s+k^2s^2)/(4k^2-D^2)=77/81920>L^2/4,
$$
impossible.

Consequently $t^3$ is real and a phase rotation makes $t$ real. Now $a^3,b_0^3,ab_0$ are real too. A further table symmetry $E_\pm\mapsto\zeta^{\pm i} E_\pm$ for some integer $i$ makes $a,b_0$ both real. Thus $z=A e+B' b+i C X$ with real coefficients and $C\ne0$. Substitution gives
$$
 A+3B'=-1,\qquad C^2=A^2-A/2,\qquad 2(B')^2-(30/7)C^2=B'.
$$
The two possibilities for $(A,B',C^2)$ are
$$
 (-5/32,-9/32,105/1024),\qquad (7/8,-5/8,21/64).
$$
Their squared norms are $349/2560,21/32$. Only the first qualifies, which proves the height. It satisfies $\|\operatorname{Re} z\|^2=173/5120<m/4$, proving the asserted $J$ equality. The actual complex gap is $315/262144>0$. For comparison the lifted bound from the real saddle alone gives $\sigma^2\ge2197/301$.

### Even the full local index and the generated subalgebra do not detect failure

Take $z=(-5e-9b+i\sqrt{105}X)/32$. On $S$ the squared singular values of $L_z$ are $1$ and the two roots of $16384 r^2-19456 r+2025$. These follow by using the orthonormal basis $2e,\sqrt{20/7}b,X$. One root exceeds one, the other is below $1/4$. In the actual table the singular values on $S^\perp$ are **all strictly below $1/2$**. Here we use the fusion and parity of [Tricritical §3](Tricritical.md), as in [SeventhPI](SeventhPI.md).

On transverse joint levels $(h,k)$ the real diagonal of $-L_z$ is $D_{hk}=(5h+9k)/32$ and the other term is $-i\sqrt{105}L_X/32$. Norton gives $L_X^2\le L_{X^2}$ with upper eigenvalue $2h+30k/7$ on each level. At $k=0$ the switched level $3/2$ is absent transversely. At the fixed levels $(1/16,3/80)$ and $(1/16,7/16)$ the squared singular value is bounded by $(17/128)^2+210/1024<1/4$. On a switched pair with $k=3/5$ and $k'=1/10$, $h'=1/2-h$, use the singular basis for the rectangular $L_X$ block. For a block singular value $s$, the largest singular value of $L_z$ there is
$$
 \sqrt{(D_{hk}+D_{h'k'})^2/4+105s^2/1024}
       +|D_{hk}-D_{h'k'}|/2.
$$
For $h=0$, use $s^2\le10/7$ and the diagonals $27/160,17/160$. For $h=1/2$, use $s^2\le3/7$ and $79/320,9/320$. Both expressions are less than $1/2$. This proves the full index assertion.

The space generated by $z,\bar z,j$ is just $S\oplus\mathbb R(j-j')$ after taking real parts and products. Indeed $X^2$ and $\operatorname{Re} z$ are independent on $e,b$. The extra orthogonal summand has cubic maximum $1/\sqrt{3-3/20}<\sigma$. It cannot raise the phase height. Any path of strictly higher minimum would project and normalize to one in $S$, by $F(q_1+q_2)\le\|q_1\|^3F(q_1/\|q_1\|)+\|q_2\|^3/\sqrt{3-3/20}$ and $\|q_1\|^3+\|q_2\|^3\le1$. The endpoints project to their original phases. Thus this really is a strict test against an argument confined to the generated subalgebra. The full reference table has perpendicular peaks elsewhere and hence equality of the global passes.

## 7. Decision

Seek a contradiction to $\sigma<\tau$ using the *joint* saddle conditions, or a second commuting primary input by another means. A specific experiment is to use the singular gap of $H=L_z$ and the transport test of §5 on the same transverse spaces, while retaining the global inequality $J(v)\le\sigma$ for **all** real unit inputs, including those outside the generated algebra. Equivalently for $f(v)\ge\lambda_2(L_v)>0$ the test reads
$$
 4m\lambda_2(L_v)^3\le3\lambda_2(L_v)+f(v).
$$
The 2A control proves one cannot discard the global test or the no-split hypothesis and infer equality from the two local index patterns. The arguments neither force the first split nor provide an Ising axis without further input.
