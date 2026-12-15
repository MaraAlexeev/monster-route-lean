# Connecting frames and testing singular minima

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent check, December 15. The proposed bridge passes. A small increase in its flexibility also gives **ordinary Lagrange multipliers at every constrained local minimum**, including singular frames. The full second-order test below takes account of which infinitesimal motions really occur. It does not establish that the minimum is zero.

Write $B$ for the positive real algebra, $j$ for its unit, $P=j^\perp$ for the primaries and $C(a,b,c)=(ab,c)$. Use the [trace assumptions](../OneDirection/README.md) and the consequences in [Half](Half.md). For a space $W$ write $W^2$ for the span of all products of two members.

## 1. Both signs occur often

For each primary unit $u$, write $M_k=\operatorname{tr}L_u^k$ on the **full** algebra. We have $M_1=0$, $M_2=4620$, and
$$
 M_4=216(\|u^2\|^2-1/3)+228\le3612.
$$
The last step uses $\|u^2\|\le4$. Let $sM_2$ be the sum of the squares of the negative eigenvalues, $N$ their count, $Q_-,Q_+$ the two parts of $M_4$, and $p$ the common sum of absolute values on either sign. Then $0<s<1$. Cauchy and Hölder give
$$
 Q_-\ge s^2M_2^2/N,\qquad p^2\le NsM_2,\qquad
 ((1-s)M_2)^3\le p^2 Q_+ .
$$
Consequently
$$
 N\ge (s^2+(1-s)^3/s)M_2^2/M_4
 \ge (2\sqrt3-3)4620^2/3612 >2742.
$$
The parentheses simplify to $3s+1/s-3$. For the strict rounding one can use $\sqrt3>1.73205$. Replacing $u$ by $-u$ proves the other sign count. Every nonzero primary multiplication therefore has rank at least 5486. By compactness some $\eta>0$ works simultaneously for all $u\in P$, giving at least 2743 eigenvalues $\le-\eta\|u\|$ whenever $u\ne0$.

## 2. One new vector, with small prescribed projections

Take $W\subset P$ of dimension $m$, $H\subset(j+W+W^2)^\perp$ of codimension $c$ in $B$, and $E\subset H$ of dimension $e$. Here and below adjoining a vector to a sum of spaces denotes adjoining its span. Suppose
$$
 c+e+1+(m+1)<2743 .
$$
Then for **every sufficiently small** $a\in E$ there is a unit $z\in H$ with
$$
 P_Ez=a,\qquad P_W z^2=0,\qquad f(z)=C(z,z,z)=0 .
$$

Minimize $F=\|w\|^2+f^2$, $w=P_W z^2$, on the indicated slice of the sphere. At a positive minimum put $u=w+3fz$. Since $z\perp W$, $u$ is primary and $\|u\|\ge\sqrt F$. The ambient gradient and Hessian are
$$
 g=4wz+6f z^2,\qquad
 D^2 F=4L_u+2(Dw)^*Dw+2(Df)^*Df .
$$
The last two terms have joint rank at most $m+1$. The spherical correction on the slice is $-\mu I$ with
$$
 \mu=\frac{(g,z-a)}{1-\|a\|^2},\qquad
 (g,z)=4\|w\|^2+6f^2 .
$$
For $a=0$ this multiplier is positive. Generally $\|g\|\le40\sqrt F$ by the cubic bound and invariance, since $\|L_b\|\le4\|b\|$. Thus $\mu\ge-40\|a\|\sqrt F/(1-\|a\|^2)$. Choose $a$ small enough that the factor is below $4\eta$. Among the 2743 negative directions there is a nonzero tangent vector annihilating both differentials, by the codimension inequality. The corrected Hessian is strictly negative along it, impossible.

For $e=0$, $H=(j+W+W^2)^\perp$, $m\le71$, the total cost is at most $1+71+2556+1+72=2701$. Start from any 48 prescribed primary vectors, allowing dependencies. Adjoin 24 vectors in succession. Every cubic on the combined list involving at least one new member vanishes. Given two ordered primary cubic-zero 24-frames $X,X'$, the resulting frame $Z$ can be used in the two arcs $X\cos t+Z\sin t$ and $Z\cos t+X'\sin t$, $0\le t\le\pi/2$. This proves path connectivity. There is no control of the cost along these arcs.

## 3. Auxiliary frames with independent mixed products

Fix a cubic-zero primary 24-frame $X=(x_i)$, write $U=\langle X\rangle$, $S=\langle j,U,U^2\rangle$, and take **any** ordered 24-tuple $Y$ of primary vectors. One can choose an orthonormal 24-frame $Z$ with
$$
 Z\perp S,Y,UY,\qquad C|_{\langle U,Z\rangle}=0,\qquad
 (x_i z_k)_{1\le i,k\le24}\text{ independent modulo } S .
$$

At step $k$ set $W=\langle U,z_1,\ldots,z_{k-1}\rangle$ and $H=(j+W+W^2+\langle Y\rangle+U\langle Y\rangle)^\perp$. Thus $m\le47$ and
$$
 c\le1+47+1128+24+576=1776 .
$$
We will take $e=576$, costing at most $1776+576+1+48=2401$ in §2.

First choose $r_1,\ldots,r_{24}\in H$ so that all 576 vectors $P_H(x_i r_b)$ are independent. At each step let $D\subset H$ span the previous vectors, of dimension at most 552. For each nonzero $u\in U$ the map $v\mapsto P_{H\ominus D}(uv)$ from $H$ has rank at least
$$
 5486-2c-552\ge1382 .
$$
Choose $r\in H$ maximizing the rank of $T_r:U\to H\ominus D$, $T_r u=P_{H\ominus D}(ur)$. If this rank were below 24, any nonzero $u\in\ker T_r$ would have $T_v u\in\operatorname{im} T_r$ for all $v\in H$. Indeed, otherwise append $u$ to a list giving independent images under $T_r$. Under $T_{r+tv}$ their exterior product has nonzero linear coefficient, contradicting maximality. This contradicts the lower rank bound. Thus $r$ supplies the next 24 independent vectors.

Take $E$ to be the span of all these vectors. Prescribe $(z_k,x_i r_b)=\delta_{ib}\epsilon$ for a sufficiently small nonzero $\epsilon$. This is equivalent to a small prescribed projection on $E$ by invertibility of the Gram matrix. Section 2 supplies $z_k$. The $r_b$ annihilate $S$ and all previous $U z_h$, since these are in $H^\perp$. Pairing with them proves independence modulo those earlier spaces. This completes the induction.

## 4. Exact tangent cone and multipliers

For tuples use $\mathcal C(X)(v)=C(Xv,Xv,Xv)$, a cubic in $v\in\mathbb R^{24}$. Write $C(X,Y,Z)$ for the similarly evaluated mixed cubic. Let $A h=3C(X,X,h)$ on primary tuples and
$$
 T=\{Y\in P^{24}: X^tY+Y^tX=0,\quad AY=0\}.
$$
One can first work on full-rank primary tuples and apply $R\mapsto R(R^tR)^{-1/2}$ at the end. This preserves zero cubic and does not change an initial velocity in $T$. In particular $A$ has the same image on primary tuples as on the tangent space to the primary Stiefel manifold, since it kills all $X M$.

**First-order test.** At a local minimum of any smooth objective on these constrained frames, its differential annihilates all of $T$. To see this take $Y\in T$, and construct $Z$ by §3. Put $V=Z+\epsilon Y+h$, $h\in(S^\perp)^{24}$. In $\mathcal C(X+tV)$ the constant and linear terms vanish identically. After dividing by $t^2$ one has
$$
 3 C(X,V,V)+t\mathcal C(V)=0 .
$$
At $(t,\epsilon,h)=0$ this holds. Its derivative $h\mapsto6C(X,Z,h)$ is onto the space of cubics. Indeed for each $h_k$ one may specify all 576 pairings $(x_i z_b,h_k)$ independently by §3. Its $\epsilon$ derivative vanishes because $Z\perp UY$. Restrict $h$ to a linear complement of the derivative kernel and apply the implicit function theorem. We get actual feasible curves after normalization with velocities $Z+\epsilon Y+O(\epsilon^2)$. The differential vanishes on every such velocity, hence on $Y$.

For the sum $D$ of unordered Norton gaps, write $K=\sum_i (L_{x_i^2}-L_{x_i}^2)$. The ambient gradient is $(2Kx_i)_i$. Consequently there exist a symmetric matrix $M$, a totally symmetric tensor $b$ and scalars $a_i$ with
$$
 Kx_i=\sum_h M_{ih}x_h+a_i j+\sum_{k,l} b_{ikl}\,x_k x_l .
$$
All numerical factors are absorbed into the multipliers. In particular $M_{ih}=(Kx_i,x_h)$ and $\operatorname{tr} M=2D$. Total symmetry of $b$ is stronger than independent one-slot stationarity.

**Second-order test.** The contingent tangent cone, meaning limits of positive rescaled displacements, is exactly
$$
 \{Y\in T:3C(X,Y,Y)\in\operatorname{im} A\}.                 \tag{1}
$$
Necessity follows by expanding along convergent secants and reducing the order-two equation modulo $\operatorname{im} A$. For sufficiency choose a primary tuple $a$ with $Aa=-3C(X,Y,Y)$. Set $V=Y+\epsilon Z$. The order-two equation is unchanged. For the trial tuple $X+tV+t^2(a+h)$, $h\in(S^\perp)^{24}$, divide the cubic by $t^3$. At $t=0$ this gives
$$
 6C(X,V,a+h)+\mathcal C(V)=0.
$$
Its linear part in $h$ is surjective for all but finitely many $\epsilon$, since a maximal minor has nonzero leading coefficient by §3. For each such $\epsilon$ solve the affine equation and apply the implicit function theorem on a complementary space. Normalization gives an actual curve with velocity $V$. Letting $\epsilon$ tend to zero yields (1) by diagonal selection. No boundedness of the order-two correction as $\epsilon\to0$ is needed.

Subtract the constraint multipliers from the objective so that the ambient differential vanishes. At a minimum its corrected Hessian must be nonnegative on **all** of (1), by the actual curves and continuity. Thus any negative direction in (1) excludes a local minimum even if its own lift was unknown. At a singular point directions outside (1) cannot justify descent by this test. This last obstruction is substantial when products of the frame have relations. Path connectivity alone supplies no monotonicity.

## 5. A single multiplier choice with bounded negative index

Let $r=2600-\operatorname{rank}A$, the deficiency in the space of cubics in 24 variables. At any local minimum, **one choice of the symmetric multipliers in §4 makes the corrected Hessian on $T$ have at most $r$ negative eigenvalues**.

Fix any initial multipliers and identify the resulting Hessian quadratic form on $T$ with a self-adjoint operator $Q$. Choose a basis of the annihilator of $\operatorname{im} A$. Apply it to $3C(X,Y,Y)$ to get $r$ quadratic forms $q_i(Y)=(B_iY,Y)$. Changing the cubic multipliers in this annihilator adds arbitrary linear combinations of $B_i$ without changing stationarity, absorbing factors of two. Section 4 gives $(QY,Y)\ge0$ when all $q_i$ vanish.

Every nonzero linear combination of the $B_i$ has negative index greater than $r$. In fact the corresponding nonzero symmetric tensor $b$ has $b(\cdot,\theta,\theta)\ne0$ for some $\theta$, by polarization. Restrict to $Y_i=\theta_i v$ with $v\in S^\perp$. The form becomes $(uv,v)$ for some nonzero $u\in U$. Because the cubic vanishes on $U$, the [slope bound](../OneDirection/PairRoute.md) gives $\|u^2\|^2\le8$ after normalization. In §1 we may therefore use $M_4\le1884$, giving at least 5258 negative eigenvalues. Restriction loses at most $\dim S\le325$, leaving more than 2600.

On the unit sphere of $T$ minimize
$$
 (QY,Y)+n\sum_i q_i(Y)^2 .
$$
The minima converge to a nonnegative number by compactness and §4. The common zero set on the sphere is nonempty by normalizing $Z$ of §3. At a minimizer $Y_n$ put $B=Q+2n\sum_i q_i(Y_n)B_i$. Then $BY_n=\rho_n Y_n$ with $\rho_n$ at least the minimum. On the tangent space the Hessian divided by two is $B-\rho_n I$ plus a positive term of rank at most $r$. Every eigenvector of $B$ with eigenvalue below $\rho_n$ is tangent. Thus its $(r+1)$st eigenvalue in increasing order is at least $\rho_n$. The coefficients $2nq_i(Y_n)$ stay bounded, since otherwise dividing by their Euclidean norm and taking a subsequence would contradict the preceding strict index bound for a unit combination. A subsequential limit gives the asserted single choice.

This applies simultaneously to all slots. It requires no regularity or preselected frame relations. The resulting index bound is a necessary condition only.
