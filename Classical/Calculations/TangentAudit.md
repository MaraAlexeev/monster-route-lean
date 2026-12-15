# Which velocities lift, and how two slots interact

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, December 15. I accept [BridgeFrameReview §§3–5](BridgeFrameReview.md) under its stated real trace and positivity assumptions. There is a sharp regularity distinction even at a zero of the gap. **Every direction in the stated cone occurs on a two-sided curve of class $C^{1,1/2}$. A curve of any better Hölder exponent exists exactly when an explicit third-order test passes, and then a real analytic curve exists.** Below I also give a joint Hessian, a two-slot inequality involving the commutator and a version of the multiplier bound with cost at most 70 for two slots. These are necessary conditions. The minimum has not been shown to vanish.

I use the notation of the reviewed note. All cubic equations are polynomial identities in the same 24 scalar coordinates. Products of subspaces denote spans. Put $U=\operatorname{span} X$, $S=\mathbb Rj+U+U^2$, $A h=3C(X,X,h)$, and write $UY$ for the products with the span of the columns of a tuple $Y$. All tuples in the lift argument are primary.

## 1. Audit of the three steps

* **Rank.** The two domain and image projections can each lose $c$ in rank, and deleting earlier outputs loses at most another 552. The resulting lower bound is $5486-3552-552=1382$. It excludes the failure of the maximal-rank argument since the image of a deficient $T_r$ has dimension at most 23. In the exterior product argument the kernel column vanishes at zero. Thus differentiating any earlier column contributes zero. The cost of the prescribed projection is indeed at most $2401<2743$. The Gram matrix need only be invertible at the individual step. No uniform lower bound on its least eigenvalue is needed.
* **Extra independence.** At step $k$ the test vectors $r_b$ already annihilate $S+UY$ and all earlier $U z_h$. Pair a proposed dependence with the test vectors for its last occupied column. The matrix for this column is $\epsilon I$, so its coefficients vanish. Thus all 576 products are independent even modulo $S+UY$. In particular, with $E=((S+UY)^\perp)^{24}$,
  $$
  Z\in E,\qquad C(X,Z,Z)=0,\qquad
  E\longrightarrow\operatorname{Sym}^3(\mathbb R^{24})^*,\quad h\longmapsto 6C(X,Z,h)
  $$
  is onto. We can prescribe every coefficient before symmetrization.
* **Singular points.** The polar normalization preserves the cubic and fixes every velocity satisfying the linearized Gram equation. In the first implicit function argument the correction at $t=0$ has zero derivative in $\epsilon$ because $Z\perp UY$. The resulting family really does span the linearized tangent space. For the cone, the leading coefficient of the chosen minor at large $\epsilon$ is nonzero. Diagonal selection of sufficiently small secants is valid even if the individual corrections diverge. A direct lift below removes this limiting step.
* **Penalty.** The lower bound for the negative index before compression is $(2\sqrt3-3)4620^2/1884>5257.94$. At least $5258-325=4933$ survive. For $q_i=(B_iY,Y)$, the constrained Hessian divided by two is $B-\rho I+4n\sum_i (B_iY)(B_iY)^t$ on the tangent space. Here $B=Q+2n\sum q_i B_i$ and $\rho$ is the penalized value plus $n\sum q_i^2$. Low eigenspaces are perpendicular to $Y$, so no extra index is lost to the radial condition. Dividing by the norm of an unbounded multiplier vector would give a unit combination having at most $r$ negative eigenvalues, impossible. If $r=0$ the Hessian condition holds directly. The limit gives one multiplier for the full space. It need not be the best choice for each restriction.

## 2. Actual curves and the third-order test

One useful fact follows immediately from the extra independence. For **any** linear map $L$ from $E$ to cubics and **any** cubic $d$, the equation
$$
3C(X,H,H)+LH+d=0
$$
has a solution $H\in E$ at which the derivative onto cubics is surjective. Substitute $H=(Z+h)/s$, multiply by $s^2$, and apply the analytic implicit function theorem at $s=0,h=0$ on a complement to the derivative kernel. For any sufficiently small nonzero $s$ the derivative stays onto.

Let $Y$ satisfy the linearized Gram and cubic conditions. The cone test asks for some $a$ with
$$
Aa=-3C(X,Y,Y). \tag{1}
$$
Given such an $a$, set $t=\sigma s^2$ with $s\ge0$ and $\sigma=\pm1$. Use the trial tuple
$$
R=X+tY+t^2 a+s^3 H,\qquad H\in E.
$$
Since $AH=C(X,Y,H)=0$, the cubic is divisible by $s^6$. At zero its quotient is
$$
3C(X,H,H)+\sigma\big(6C(X,Y,a)+\mathcal C(Y)\big).
$$
For each sign take a regular solution as above and then solve for $H(s)$ analytically near zero. The two arcs in $t$ glue with derivative $Y$ and derivative error $O(\sqrt{|t|})$. The derivative on each side is analytic in $\sqrt{|t|}$, giving the full Hölder assertion. Polar normalization finishes the construction.

The stronger test asks for **one choice** of $a$ in (1) and a tuple $b$ satisfying
$$
Ab=-6C(X,Y,a)-\mathcal C(Y). \tag{2}
$$
For sufficiency try $R=X+tY+t^2(a+H)+t^3 b$, $H\in E$. Divide the cubic by $t^4$. At zero the result is
$$
3C(X,a+H,a+H)+6C(X,Y,b)+3C(Y,Y,a+H).
$$
Once again the regular solution and the analytic implicit function theorem apply. Polar normalization is analytic. The test specifies the velocity only, since $H$ may change the second coefficient.

Conversely even a feasible displacement $R=X+tY+J(t)$ with $J(t)=o(|t|^{3/2})$ forces (1) and (2). The cubic gives $AJ/t^2\to-3C(X,Y,Y)$. On a fixed complement of $\ker A$, the corresponding component of $J/t^2$ therefore converges to a solution $a_0$ of (1). Project the cubic to the quotient by
$$
\operatorname{im} A + 6 C(X,Y,\ker A)
$$
and divide by $t^3$. The quadratic term in $J$ tends to zero there. The resulting identity puts $6C(X,Y,a_0)+\mathcal C(Y)$ in the displayed sum, precisely the freedom to adjust $a_0$ by $\ker A$ and solve (2). This includes every $C^{1,\alpha}$ curve with $\alpha>1/2$.

**Sharp example.** Use the 24 orthogonal frame momenta $x_i$ of [MixedSplit §1](MixedSplit.md) in reference Moonshine. The mixed products are zero, the squares are the 24 diagonal quadratics multiplied by four, and $D=0$. Let $v=q(E_{12}+E_{23}+E_{13})$, where $E_{ij}$ is the symmetric off-diagonal edge. Then $x_i v=0$ for every $i$ and $f(v)=6$ by the triangle product. Take $Y_i=\theta_i v$ with three nonzero entries of $\theta$. These velocities satisfy the linearized constraints and (1) with $a=0$. In (2) the mixed term is always zero. In coordinates $s_i$, every cubic in $\operatorname{im} A$ is a sum of $s_i^2$ times linear forms, whereas $6(\theta\cdot s)^3$ has a nonzero square-free monomial. Thus even at this global minimum the exponent $1/2$ cannot be improved in general.

## 3. Full Hessian and a two-slot inequality

Use the symmetric tensor $b_{ijk}$ of stationarity in the reviewed note, in the normalization
$$
Kx_i=\sum_j M_{ij}x_j+a_i j+\sum_{jk}b_{ijk}x_jx_k.
$$
Write $L_i=L_{x_i}$, $B_{ij}=\sum_k b_{ijk}x_k$ and
$$
N_{ij}=L_{x_ix_j}-\tfrac12(L_iL_j+L_jL_i),\qquad K=\sum_i N_{ii}.
$$
The quadratic form to test is half the corrected Hessian. In block convention $Q(Y)=\sum_{ij}(y_i,Q_{ij} y_j)$ it is
$$
Q_{ij}=\delta_{ij}K-M_{ij}I-N_{ij}+\tfrac32[L_i,L_j]-2L_{B_{ij}}. \tag{3}
$$
To check the skew coefficient, expand twice the gap sum as $\|\sum_i x_i^2\|^2-\sum_{ij}\|x_i x_j\|^2$. The coefficient of $t^2$ in the gap sum itself is
$$
\sum_i (y_i,Ky_i)+2\|\sum_i x_i y_i\|^2
 -\sum_{ij}(x_i y_j,x_j y_i)-\sum_{ij}(x_i x_j,y_i y_j).
$$
The two operator products in block $ij$ are $2L_iL_j-L_jL_i$. Subtract the Gram pairing with $M$ and $2/3$ times the cubic pairing with $b$. This yields (3), including $Q_{ji}=Q_{ij}^t$. The commutator term is invisible for all rank-one velocities.

Let $V\subset S^\perp$ satisfy $V^2\perp U$. Every tuple in $V^{24}$ lies in the cone and the last term of (3) vanishes there. No assumption on $C|_V$ is needed. Define
$$
d_i(v)=(v,(K-N_{ii}-M_{ii}I)v).
$$
For $v,w\in V$ each $d_i(v)\ge0$. Applying positivity to slots $i,j$ with speeds $v,w$ gives
$$
\left| -(v,(N_{ij}+M_{ij}I)w)+\tfrac32(v,[L_i,L_j]w)\right|
\le \sqrt{d_i(v)d_j(w)}.
$$
Interchange $v,w$ and subtract to get the multiplier-free commutator test
$$
3|(v,[L_i,L_j]w)|
\le \sqrt{d_i(v)d_j(w)}+\sqrt{d_i(w)d_j(v)}. \tag{4}
$$
It suffices that $v,w\perp S$ and $v^2,vw,w^2\perp U$. In particular two directions of zero cost for both slots must annihilate the corresponding commutator pairing. In searching for a violation one need not impose orthogonality between $v$ and $w$, or impose any cubic of the new directions alone.

## 4. A smaller multiplier search and a projection test

Fix a subset of $k$ slots, after any orthogonal change of frame. Restrict to velocities in these slots with entries in $S^\perp$. In the quadratic obstruction $3C(X,Y,Y)$ only monomials with at least two of their three factors in those slots occur. Thus the dimension $r_k$ of the span of the **restricted obstruction forms** is bounded by
$$
r_k\le \min\left(r,\binom{k+2}3+(24-k)\binom{k+1}2\right).
$$
Use a basis of those forms in the penalty proof. A nonzero combination has nonzero restriction tensor on the two moving indices, so some $\theta$ supported on those slots gives a nonzero $b(\cdot,\theta,\theta)$ by polarization. The negative-index argument is unchanged. A common zero on the restricted sphere comes from one column of the auxiliary frame. Consequently a choice of the original stationary multipliers makes (3) have at most **24 negative eigenvalues for one slot, 70 for two**, or $r_k$ if smaller, on this restricted space. The choice can depend on the slots. For $k=2$ only the three vectors $B_{ii},B_{ij},B_{jj}$ enter. Their components along the two selected axes are linked by tensor symmetry.

There is also a direct contraction with [GapOperator](GapOperator.md). Using its stated spectral identity, let $\Pi$ denote projection on the $-52$ space, $\mathsf m$ primary product contraction, and $a_*=13858/3$. For tuples perpendicular to $U$ put $R=XY^t+YX^t$, acting on the primary space. Then $\operatorname{tr}R=0$, $\|R\|^2=2\|Y\|^2$, and
$$
\tfrac12\langle R,G(R)\rangle
=2\|Y\|^2-27\|\Pi R\|^2+\frac{1859}{a_*}\|\mathsf m(R)\|^2.
$$
Indeed the scalar term vanishes and the squared norm of projection onto primary multiplication operators is $\|\mathsf m(R)\|^2/a_*$. Expanding the gap objective at $XX^t+tR+t^2YY^t$ replaces the three cross sums in §3 by this single expression. Thus on $V^{24}$ as above a necessary condition is
$$
27\|\Pi R\|^2\le
\sum_i(y_i,(K+2I)y_i)-\sum_{ij}M_{ij}(y_i,y_j)
+\frac{1859}{a_*}\|\mathsf m(R)\|^2.
$$
The last positive term disappears on the kernel of $Y\mapsto\sum_i x_i y_i$. Existence of a useful vector in this kernel with large $\Pi R$ remains open. The spectral statement from GapOperator is an input to this last reformulation only.

## 5. A direct solvability lemma and zero-cost directions

There is a shorter way to obtain the regular solutions used in §2, and a further test at a null vector of (3).

Let $F(w)=F_2(w)+F_1(w)+F_0$ be any quadratic map between finite-dimensional Euclidean spaces with target dimension $d$, the subscripts denoting homogeneous degrees. Suppose every nonzero scalar combination of $F_2$ has more than $d$ negative eigenvalues. **Then $F$ has a zero.** Compactness gives a uniform $\eta>0$ such that for every unit combination at least $d+1$ eigenvalues are at most $-\eta$. Minimize $\|F(w)\|^2+\epsilon\|w\|^2$ for $\epsilon>0$. At a minimizer with residual $r=F(w)\ne0$, choose a unit direction $h\in\ker DF(w)$ in this negative subspace for $r/\|r\|$. The coefficient of order two is
$$
2(r,F_2(h))+\epsilon\ge0,
\qquad \|r\|\le\epsilon/(2\eta).
$$
Stationarity against $w$ gives
$$
\epsilon\|w\|^2=-(r,2r-F_1(w)-2F_0).
$$
These two inequalities bound $\|w\|^2$ by a constant times $1+\|w\|$ uniformly as $\epsilon\downarrow0$. A convergent subsequence proves the claim.

Apply this with $F_2(H)=3C(X,H,H)$ and $H$ in the 24th power of any subspace of $S^\perp$ of codimension at most 2657 **in the full algebra**. A nonzero cubic functional restricts on some $H_i=\theta_i v$ to multiplication by a nonzero member of $U$. The index is at least $5258-2657=2601$, so arbitrary affine terms are allowed.

For a shorter version of the auxiliary-frame construction when only the lift is wanted, choose columns $z_k$ in order. At step $k$ work in
$$
H_0=(S+UY+\sum_{h<k} U z_h)^\perp,
$$
of codimension at most $901+552=1453$. Choose fresh test vectors $r_b\in H_0$ as in §1, so their 576 projected products with the $x_i$ are independent. Prescribe $(z_k,x_i r_b)=\delta_{ib}$ and solve $(x_i,z_k^2)=0$ for all $i$ by the lemma with $d=24$. Indeed the affine slice has translation space of codimension at most $1453+576=2029$. This gives all the properties used in §2. Neither orthonormality of $Z$ nor $\mathcal C(Z)=0$ is needed there.

Finally let $Y$ be in the cone and $Q(Y)=0$ at a local minimum. For **any** $H\in T$ with $6C(X,Y,H)\in\operatorname{im}A$, there is a tuple $W$ with entries perpendicular to $S+UY+UH$ and
$$
3C(X,W,W)=-3C(X,H,H).
$$
The cost is at most $325+576+576=1477$, so the lemma applies. Both lines $Y+t(H\pm W)$ lie exactly in the quadratic cone for all $t$. Positivity on each line gives $Q(Y,H\pm W)=0$ by polarization, hence $Q(Y,H)=0$. By linear algebra, **for each null velocity in the cone a stationary choice of multipliers puts that velocity in the kernel of the corrected Hessian on all of $T$**. Indeed the functional $Q(Y,\cdot)$ factors through $6C(X,Y,\cdot)$ modulo $\operatorname{im} A$, precisely the available multiplier adjustment. The choice may depend on $Y$. The same construction without a null velocity, solving against any $H\in T$ with $W\perp S+UH$ columnwise, writes $H$ as the average of $H+W$ and $H-W$ in the cone. This gives another proof of first-order stationarity.

For example take $v\in S^\perp$ with $v^2\perp U$ and $d_i(v)=0$. Put $Y$ in slot $i$ only. Testing the kernel statement against a velocity $h$ in slot $j$ gives the concrete simultaneous restrictions
$$
\big(\delta_{ji}K-M_{ji}I-N_{ji}+\tfrac32[L_j,L_i]\big)v
\ \in\ S+Uv
\qquad(1\le j\le24).
$$
Indeed $h$ can be any vector perpendicular to $S+Uv$, so the cubic multiplier term disappears. Unlike (4), this test needs no equation on $h^2$.
