# Independent check of the two transport arguments

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical review, 15 December 2026.

**Both main arguments pass.** I checked [SelectionPI](SelectionPI.md) and [CommutingRank](CommutingRank.md) under the real, positive, invariant metric and the four mixed traces in [Recovery](../Reconstruction/Recovery.md). The coefficient $26/141$, the scalar extension, both rank arguments, the two sharp bounds on the determinant locus and the exact binary Betti count agree. The global proof needs the tangents to actual smooth strata. Replacing them by the whole energy-one spaces would invalidate the cubic-vanishing step.

Two additional conclusions follow. Each stress stratum contributes its full incidence dimension before taking the maximum. The complement also has a first possible homotopy group in degree $100627$ which is free abelian on the axes, with explicit linking spheres. Neither conclusion proves that an axis exists. The Potts application needs the extra implication discussed at the end.

## 1. The repeated fifth coefficient

Use $j=\omega/2$, $C(x,y)=[L_x,L_y]$ and $W(x,y;a,b)=(xa,yb)-(xb,ya)$. Thus $W=(a,C(x,y)b)$. On skew matrices the self-adjoint operator $K+I/3$ in [Foundations §2](../Reconstruction/Foundations.md) has eigenvalues $282,0$. Pairing the two skew outer products gives a factor of two, so
$$
 \langle C(x,y),C(a,b)\rangle_{\rm HS}=564 W(x,y;a,b).
$$
In particular
$$
 L_{x^2}=L_x^2+\tfrac1{564}C(x,\cdot)^*C(x,\cdot).
 \tag{1}
$$

For the fifth calculation take $x,y,a,b$ primary. In the cyclic full trace on five primary inputs there are five ways to visit the scalar line once. Each contributes the adjacent tree with factor $1/3$ from the two off-diagonal columns. There are five ways to visit twice, necessarily nonadjacent on the cycle. They give an adjacent metric pair times a cubic with factor $1/9$. A third visit is impossible. In the order of Recovery the coefficients on **primary trees and pairings** thus become
$$
 (89/3+1/3,4,-22,185/9+1/9,10/3)=(30,4,-22,62/3,10/3).
$$
Both words contain $x$ twice, so no alternating remainder survives.

Here is an independent subtraction ledger. Write $\Delta$ for the value on $xxyab$ minus that on $xxyba$. Put
$$
\begin{aligned}
 A&=[xy|a|xb]-[xy|b|xa],\\
 B&=[xx|a|yb]-[xx|b|ya],\\
 E&=[xb|x|ya]-[xa|x|yb],\\
 M&=(x,b)f(x,y,a)-(x,a)f(x,y,b),\\
 R&=(y,b)f(x,x,a)-(y,a)f(x,x,b).
\end{aligned}
$$

| Summand before cycling | $\Delta$ of its cyclic sum |
|---|---|
| $[12\mid3\mid45]$ | $A-B+E$ |
| $[14\mid3\mid25]$ | $-2E$ |
| $[15\mid3\mid24]$ | $-A+B+E$ |
| $g_{12}f_{345}$ | $M-R$ |
| $g_{13}f_{245}$ | $-M+R$ |

The $E$ coefficient is $30-8-22=0$. The difference is $52(A-B)+(52/3)(M-R)$. Expanding the two full products using $xy=x*y+(x,y)j/3$ gives
$$
 W(xy,x;a,b)=A+M/3,\qquad W(x^2,y;a,b)=B+R/3.
$$
The omitted term in each expansion is symmetric in $a,b$ and cancels. In the Hilbert–Schmidt pairing the anticommutator is skew and equals $[L_x^2,L_y]$. Transpose and cyclicity give
$$
 \langle\{L_x,C(x,y)\},C(a,b)\rangle
 =-2\operatorname{tr}(L_x^2L_y[L_a,L_b])
 =104\big(W(x^2,y;a,b)+W(x,xy;a,b)\big).
$$
The ratio is $104/564=26/141$. The testing commutators span the projection space, and $y=j$ gives zero on both sides. For $x=x_0+t j$ the right-hand commutator sum changes by $3t C(x_0,y)$. Therefore the linear family
$$
 T_x=(141/26)\Pi\{L_{x_0},\cdot\}+3t I
$$
has exactly the required action. Applying the primary formula blindly to the scalar part would have given a wrong factor.

I also ran the local [short-trace contraction](../AxisMoments/fifth_from_ranks.py) with assertions enabled. The three integers were all $60315403447894794439968$, with zero degree-five replacements. The local [selection check](selection_pi.py) passed. The ledger above separately checks the signs and the conversion to full multiplication.

## 2. Constant rank and exact support

For the primary sphere flow the derivative is $\dot C=(T_x-fI)C$. In fact, if $Y_t$ transports primary inputs by $\dot y=F_x y$ and $R_t$ transports outputs by $T_x-fI$, then
$$
 C(x(t),\cdot)Y_t=R_t C(x(0),\cdot).
$$
Both fundamental solutions are invertible at every finite time. The sphere field is smooth and complete. Its derivative on the cubic is $3\|\dot x\|^2$. A maximum on a closed rank sublevel is stationary even if the sublevel itself is singular. The relation $x^2=f x+j/3$ has distinct real roots in the unital plane. At a resulting stress $e$, equation (1) gives $C(e,\cdot)^*C(e,\cdot)=564L_e(2I-L_e)$. Removing the unit from the domain and rescaling the centered input leave the rank unchanged.

Equation (1) identifies $S_x$ with the common kernel of $L_x$ and $C(x,\cdot)$. If $u\in S_x$, then $u^2x=0$ by commutation and $C(u^2,x)=0$ by transport. Polarization proves closure. The orthogonal projection $p$ of $j$ is its unit by invariance. For every stress $e$, both endpoints commute with $L_e$ by Norton applied to $e$ or $\omega-e$. A product between opposite endpoints belongs to both and vanishes. Their squares are perpendicular, so their full multiplications commute too. Taking $e=2p$ proves $S_x=B_2(e)$.

The unit $q$ of the subalgebra generated by $x$ lies in $B_0(e)$, and $j-q$ is an idempotent annihilating $x$. Hence $j-q\in S_x$ by Norton. Multiplying by $p$ gives $j-q=p$. This covers the nonsingular case by taking $p=0$. At $x=0$ the support stress is $\omega$ and the union over proper stresses still contains zero since a stationary primary line supplies a proper stress.

**Exact transport on the full sphere.** For the full vector field $\dot x=x^2-fx$ with $f=(x^2,x)$ and $\dot y=xy$, write $b=xy$, $J=C(x,y)$. Direct differentiation gives
$$
 \dot b=(2L_x-fI)b-Jx,\qquad \dot J=(T_x-fI)J .
$$
If $y(0)\in S_{x(0)}$, both outputs stay zero and $y$ itself is constant. Reversing the flow shows $S_{x(t)}=S_{x(0)}$ as actual subspaces. This uses full multiplication in the input equation. The earlier primary flow includes a subtraction along $j$ and has only the commutator rank conclusion from this calculation.

**A sharper incidence statement.** On a smooth semialgebraic stratum $D$ of proper nonzero stresses of dimension $k$ with constant endpoint dimensions $m_0,m_2$, consider
$$
 \{(e,x): e\in D,\ x\in B_0(e),\ \dim S_x=m_2\}.
$$
This is open in the rank-$m_0$ kernel bundle. Indeed $B_2(e)\subseteq S_x$, and the maximal possible rank of $L_{x^2}$ there is attained at $x=\omega-e$. The open set is even dense in each fiber by the nonzero minor test. Projection to $x$ is injective since $e=2P_{S_x}j$ is then determined. Its semialgebraic image therefore has dimension **exactly** $k+m_0$. Every nonzero singular vector is accounted for on its own support stratum. The global dimension is the maximum of these sums. This also explains why intersections of the larger, unrestricted kernel families do not cost dimension in this computation.

For the determinant at $x$, write $m=\dim S_x$. Both signs of a perturbation show the kernel block starts in degree two. In a determinant term the numbers of entries in the two rectangular blocks agree, so the order is at least $2m$. Along $x+t p$ the matrix is $L_{x^2}+t^2 L_p$ with identity action of $L_p$ on $S_x$ and positive definite constant block on $S_x^\perp$. This gives exact order $2m$. The endpoint bound $G(c)$ increases strictly through $47/2$, since the positive denominator decreases and the numerator increases. Equality $m=96256$ for $x\ne0$ forces $2p$ to be complementary to an axis, placing $x$ on its line. Conversely the axis spectrum gives this kernel dimension on the entire punctured line.

## 3. The estimates for moving stress families

Orient to smaller charge, refining strata or applying the complementary involution as needed. Use $p=1-c/12$, $u=p^2$, $a=e-c\omega/24$, $H=F_a-pI$, $d=196883$, $A=13858/3$ as in SelectionPI. For every tangent $y$ choose a twice differentiable curve in the smooth stratum with velocity $y$. Differentiation gives $L_e y=y$ and $(I-L_e)e''=y^2$. Consequently $y$ is orthogonal to both stress lines and $U^2\perp B_1(e)$ by polarization. All of this remains true after restricting the tangent space to any smaller subspace.

For $T=P_U$ and $V=P\ominus U$, the $U,U$ block of $F_y$ vanishes for $y\in U$. Summing the squared norms of one rectangular block over a basis of $U$ gives $\langle T,K(T)\rangle$ by symmetry of the cubic. The other block has the same norm. Thus $z=Ak-2\langle T,K(T)\rangle$. Exchanging the fixed input and a matrix index gives $2(v,Zv)\le A\|v\|^2$ on $V$. The scalar component of $T$ has squared norm $k^2/d$, and testing its slice component against $F_a$ gives at least $k^2u/(3A(1-u))$. On the remainder the symmetric fourth contraction has polynomial $K^2-(148/3)K-(1085/9)I=0$, with smaller root $-7/3$. These recover (2) of SelectionPI.

Using $a*a=2pa$ and $\|a\|^2=3(1-u)$, my fourth-moment expansion was
$$
 h_4=2050(1-u)^2+(2576-21576+83148)u(1-u)+196883u^2.
$$
This gives the stated coefficients $2050,60048,134785$. The quadratic trace gives $h_2=13858+183025u$. For unit $y\in U$, the alternating trace before shifting is $40+(176/3)u$. Shifting adds $(A-1798)u$, giving $40+2880u$. The difference between $\operatorname{tr}(H^2 Z)$ and the sum of the alternating traces is half a sum of squared commutator norms on $V$. Centering $H^2$ **on $V$** and using $\operatorname{tr} Z^2\le Az/2$ gives the claimed Cauchy bound.

I checked the numerical cutoffs with exact fractions. The coefficients of $h_4-h_2^2/r$ in ascending powers of $u$ are as follows.

| $k$ | $r=d-k$ | Numerators over common denominator $r$ |
|---|---|---|
| 95850 | 101033 | $15073486,994108684,-19880417720$ |
| 95230 | 101653 | $16344486,1031338444,-19796851020$ |

* In the first row $z/k\le124$, so the divided upper bound is at most $124(0.138+1.82u)+22+700u<40+2880u$. Here $(22+700u)^2>3(150+10000u)$ for $u\ge0$. This excludes any tangent of dimension at least $95850$.
* For $0\le p\le1/8$, the proposed sum at least $96247$ first gives $k\ge95239$ since $m\le1008$. Restriction to $95230$ is legitimate. The second variance is increasing through $u=1/64$, where it is $28288956013/104092672<275$. The centered stress line is removed once. The other $m-1$ endpoint vectors are in $V$ with $H^2=1$, so $(m-1)25/36\le275$ gives $m\le397$. Thus $k+m\le95849+397=96246$.
* The floors of the roots in the three middle ranges are $94342,83134,51202$. The floors of the opposite endpoint bounds at the respective right edges are $1645,4638,16464$. Even the largest sum is below $96246$.
* For $c\le3$, the ratio at energy one from [the endpoint defects](EndpointReview.md) is $(8-c)^2(16-c)^2/[2(c^2+7c+4)^2]\ge4225/2312>9/5$. Thus $\dim B_0(e)+(9/5)k\le G(24-c)$ and $\dim B_2(e)\le15$. The only possible sum of $96256$ comes from $c=1/2$. When counting kernels of stresses of charge at least one, either $c\ge1$, giving $G(24-c)\le470603/8$, or one must count the small stress's energy-two endpoint. In the latter case $k\le(5/9)96256$ already suffices.

A finite semialgebraic stratification with constant ranks exists by the minor tests. The resulting dimension bounds apply to the images as well as the incidences. The finitely many axis kernels exhaust the top dimension. A linear space of that dimension contained in $N$ must equal one of them, by taking its intersections with the finitely many pieces and comparing dimensions.

## 4. Global topology and explicit normal spheres

The proper stress set is compact by the charge bounds. Each axis is isolated even in that set since $2(L_e-I)$ is invertible there. The axes form a closed compact set of isolated points, hence are finite. Removing any subset of them from the proper stress parameter space still leaves a compact set. The corresponding union of kernels on the sphere is closed by compact projection.

For a nonzero common vector of an axis kernel and any distinct stress kernel, the support stress $s=2P_{S_x}j$ contains both stresses in $B_2(s)$. It cannot equal the axis $e$ as $B_2(e)$ is a line. Then $s-e$ is a nonzero stress perpendicular to $e$. Thus the intersection lies in the kernel union for charges at least one. This union has real dimension at most $96246$ by §3, so its link has dimension at most $96245$. The link of the union after deleting all axes from the parameter set has dimension at most $96254$.

Triangulate the compact link $X=N\cap S^{196883}$ compatibly with these closed subsets. Mayer–Vietoris in **integral cohomology** in degree $96255$ splits off one $\mathbb Z$ per axis sphere. Both adjacent intersection terms vanish by the dimension bound. The residual link contributes zero. Alexander duality and radial retraction give
$$
 H_{100627}(B\setminus N;\mathbb Z)\cong H^{96255}(X;\mathbb Z)
 \cong\mathbb Z^{\#\text{axes}}.
$$
The complement is $100626$-connected. Extend a sphere map of dimension at most $100626$ to a disk in $B$, then approximate relative to the boundary collar by a smooth map transverse to a finite smooth stratification of $N$. One can first smooth the boundary map within the open complement. Every stratum has codimension at least $100628$, greater than the disk dimension. Hence the extension misses $N$. Hurewicz identifies the displayed group with $\pi_{100627}$, and universal coefficients give the exact Betti count in SelectionPI over $\mathbb F_2$ and over every field.

**Concrete generators.** At $x_e=\omega-e$ we have $S_{x_e}=\mathbb R e$ for an axis. No other proper stress kills this vector. The compactness argument above gives a neighborhood where $N$ agrees with the single plane $B_0(e)$. Take a small sphere in $x_e+B_0(e)^\perp$ about $x_e$. Its dimension is $100627$. The map on the complement given by normalized orthogonal projection to $B_0(e)^\perp$ has degree one on this sphere and degree zero on the other such spheres, since it extends over their balls. These classes form a basis by the free abelian rank calculation. This construction presupposes the axes.

As a local check, the quadratic homogeneous term of $D(x_e+h)$ is
$$
 \det\!\left(2L_{x_e}|_{e^\perp}\right)
 \frac{2}{\|e\|^2}\big(h,L_e(L_e-I)^2h\big).
$$
Indeed the Schur complement at the kernel line subtracts the contribution of $2L_{x_e h}$ through $(2L_{x_e}|_{e^\perp})^{-1}$ from that of $L_{h^2}$. On the energy-$\lambda$ space the resulting factor is $2\lambda-2\lambda^2(2-\lambda)=2\lambda(\lambda-1)^2$. The form is positive definite in the normal directions since the axis has no energy one.

## 5. Moving the commuting space and splitting it

Polarize $T_xC(x,z)=C(x^2,z)+C(x,xz)$. Writing $R=C(xy,z)$, $S=C(yz,x)$ and $U=C(zx,y)$, the first right side becomes $2R-S-U$ and the cyclic right side with $(z,x,y)$ becomes $2U-R-S$. Subtraction gives
$$
 3\big(C(xy,z)+C(y,xz)\big)
 =2T_x C(y,z)+T_y C(x,z)-T_z C(x,y).
$$
With $x$ the first moving column this closes on the pairwise commutators of the columns. Their system is linear homogeneous with continuous coefficients along the given path. Local existence suffices. If $q$ is the subalgebra unit, the vector $q+t x(t)$ solves transport from $q$, proving $q$ stays in the moving span.

For every $y\in A$, the idempotent $j-q$ kills $y$. Norton therefore gives $C(q,y)=0$ on the ambient table. The compact maximizing incidence in CommutingRank is nonempty for $k\ge2$. The normalized perpendicular projection of the first column has velocity $v=x^2-q/\|q\|^2-fx$, so stationarity implies $v=0$. The polynomial has discriminant $f^2+4/\|q\|^2>0$ and both idempotent summands of $q$ are nonzero.

For a chosen commuting input $y$, applying $[L_{q_i},L_y]$ to $q_i$ gives $L_{q_i}^2 y=L_{q_i} y$. The two projections land in smaller unital subalgebras. Their elements are opposite endpoints in the ambient algebra, since $q_1+q_2=q$ acts as identity on $A$. Cross products and cross commutators vanish. The two remaining same-side commutators are orthogonal by the $564W$ formula, so cancellation forces both to vanish separately. Projection to the two sides together is injective. Induction thus yields at least $k$ pieces. Conversely orthogonal stresses commute and are independent by Norton. Adjoining $j$ and removing its line give precisely the claimed primary shift by one.

**Preserving specified stresses.** If a partition $\omega=\sum_i e_i$ into orthogonal stresses is prescribed, its simultaneous commutant in $B$ is exactly $\bigoplus_i B_2(e_i)$. Indeed the commuting condition gives $y=\sum_i L_{e_i}y/2$ with each summand in the indicated space. The converse follows from the endpoint argument. The maximum dimension of a commuting space containing all these stresses is therefore the sum of the individual maxima on $B_2(e_i)$, since pairwise orthogonality of the commutators again passes commutation to every projection. Applying the theorem there realizes this constrained maximum by a refinement of the prescribed partition.

**Scope of the last applications.** The bound $48$ uses only the charge budget. The $35$-piece consequence uses the unitary Virasoro charge list in the stated weight-two setting. At most two Ising pieces would cost at least $1+33(7/10)>24$. For $25$ pieces, a charge $c\le24/25$ gives a unit cubic value $\sqrt{8/c}>\sqrt{320/39}$, so the proposed signed gap applies to the global maximum under its full VOA hypotheses. In the Potts branch the first immediate symmetry has order three. For the asserted involutory sign, explicitly invoke the extra [Potts-to-Ising construction](../AxisMoments/PottsRotations.md) as well. If that construction is granted, a Potts **global** maximum is excluded because the recovered axis gives cubic value four. This qualification leaves the commuting-space theorem unchanged.

These are local mathematical and arithmetic checks. I did not independently verify the external VOA results or the separate Potts reconstruction.
