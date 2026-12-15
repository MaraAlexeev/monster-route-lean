# Independent review of the generic output counts

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical check of [GenericOutputs](GenericOutputs.md), 15 December. **Both alternating claims and both symmetric rank formulas pass.** The same-side threshold 6,527 is sharp. For the mixed threshold the argument proves sufficiency of 217. Counting permits 109. The proof gives no optimality between them.

There is one small numerical edit in the symmetric proof. The cited trace calculation actually gives ranks at least **5,910, 5,908 and 5,906** before and after the two hyperplane restrictions. The weaker stated 1,258 at the middle stage would by itself leave equality with $2m$ after the second restriction at $m=628$. Use the stronger numbers or allow equality in the incidence calculation.

Two further consequences below concern [StateCheck §7](StateCheck.md). They are independent additions to the generic counts. In particular, the earlier correction estimate shows that **at most twelve shared output dimensions already imply zero on that very splitting**, assuming the four trace laws.

## 1. Alternating counts

Use $L=\operatorname{im} Q$, $b=21296876$, $n=196883$ and $c=10168/47=2b/n$. The partial trace is the sum of the sectional Gram entries over an orthonormal basis completed from the given unit vector. The scalar eigenvalue 61,008 of the symmetric rearrangement of $R$ yields the stated $c$ after division by 282. There is no second factor of two in this particular sum.

For a nonzero rank-$r$ skew matrix $A$, write $V=\operatorname{im}A$ and $K=\ker A$. Schur elimination of the invertible $V$ block gives a zero $K,K$ block in each first variation of fixed rank. Hence the dimension of every smooth piece of the rank-$r$ locus in $L$ is at most
$$
 \dim (L\cap(V\wedge E))\le\operatorname{tr}_{V\wedge E}Q
 =cr-\operatorname{tr}_{\wedge^2V}Q\le cr.
$$
The first inequality uses orthogonal projection and positivity. This step does not require constant dimension of the tangent intersection. The nonzero locus is a product of its unit slice with a positive radial coordinate. Thus the unit forms have dimension at most $\min(cr,b)-1$, including over singular points by real semialgebraic stratification. In both tests the annihilator of the projected output is exactly the indicated subspace of $L$, by self-adjointness of $Q$. A uniform fiber codimension $\min(cr,b)$ therefore suffices. Failure is closed by the minors, and the incidence gives positive real codimension, hence a null set for smooth volume. This argument concerns each fixed $Q$ and general planes. It makes no claim that one plane works simultaneously for every table.

**Same side.** The dimension of the bad planes for fixed $A$ and $t=\dim\operatorname{proj}_V W$ is
$$
 t(r-t)-\binom t2+(m-t)(n-r-m+t)+t(n-r-m+t).
$$
The last summand counts graphs into the kernel modulo its chosen intersection. This gives the proposed codimension. Its forward difference is $3t+1-m-r$, negative until $\min(m,r/2)$. For $r\ge2m$ the bound is $\binom m2$. For $r\le2m$ it is $r(4m-r-2)/8\ge r(m-1)/4$. These bounds prove the claim. The two consecutive pair counts fall short by 5,801 and exceed $b$ by 725, respectively.

**Mixed sides.** Skew adjointness makes $W$ reducing. Its projection commutes with $A$, hence with the support projection and the polar complex structure on the support. The real dimension of the complex Grassmannian is $t(r-t)/2$ even in the worst case of a single singular value. Extra invariance constraints can only decrease this dimension. The draft's codimension formula and its two regimes are correct.

The following interpolation removes the cutoff at 866 and all auxiliary rank ranges. Take $m\le n/2$, relax to $0\le t\le m$, and put
$$
 C(r)=mr+(n-2m)t-\tfrac32t(r-t),\qquad B=m(n-m)/2.
$$
For fixed $t$ this is affine in $r$. Directly,
$$
 \begin{aligned}
 C(0)&\ge0,\\
 C(n/2)-B&=\tfrac32(t-m/2)^2+m^2/8+(n/4-m/2)t\ge0,\\
 C(n)-B&=\tfrac32(m-t)^2+(n/2-m)(m-t)\ge0 .
 \end{aligned}
$$
Interpolating on the two half-intervals gives
$$
 C(r)\ge \frac{m(n-m)}{n}\min(r,n/2).
$$
At $m=217$, $m(n-m)=42,676,522>42,593,752=2b$, and the product increases up to the midpoint. This proves exactly the desired comparison with $\min(cr,b)$. The half-integer midpoint and unattainable endpoint $n$ are only evaluation points of an affine polynomial.

## 2. Primary products

The fourth moment used in [CompatibleFrames §1](CompatibleFrames.md) gives $\operatorname{rank}L_z\ge\lceil4620^2/3612\rceil=5910$ for every unit primary $z$. Deleting one row and its column loses at most two in rank. This proves the numerical edit above. The primary part of multiplication is the compression of the full bilinear form. A further compression to $E\cap z^\perp$ handles the second formula.

For either symmetric form of rank $r$, total isotropy of the projected $t$-plane imposes $t(t+1)/2$ independent equations. In a basis paired dually to an isotropic frame, the differential onto symmetric matrices is $X\mapsto X+X^t$. The kernel and graph parameters are unchanged from §1. The codimension is $(m-t)(r-t)+\binom{t+1}2$, with forward difference $3t+2-m-r<0$ for $t<m$ and $r\ge2m$. Imposing $W\subset z^\perp$ first adds $m$ to the codimension.

Let $D=m(n-m)$, let $e$ be the claimed uncapped equation count, and let $a$ be the maximal output rank. If $a<n$, incidence over the open set of maximal rank has dimension $D+n-a-1$ by the unit sphere in the annihilator. Fixed-$z$ counting bounds it above by $D+n-e-1$. Thus $a\ge e$, proving both capped formulas. For $m>628$ take a subplane witnessing fullness and use openness by minors. The counts at 626, 627 and 628 agree. At 627 the quotient by the product span has dimension five and is spanned by the inputs. Permutations give a nonzero determinant polynomial for each prescribed set of five original columns, so their finite product is nonzero. This proves the simultaneous assertion for general ordered lists.

## 3. A stronger implication of a small integer overlap

This uses the earlier [FirstOrbit correction estimate](../Notes/FirstOrbit.md#correcting-an-arbitrary-approximate-symmetry) and the rearrangement and symmetrization estimates of [StateCheck §7](StateCheck.md). It is separate from the incidence proof.

Write $g$ for the primary sign with the better orientation, $T=\wedge^2g$, and $D_g=(I-Q)TQ$. For a splitting, $T=I-2P$ with $P$ the mixed projector. Then
$$
 D_g^*D_g|_L=4(QPQ-(QPQ)^2)|_L,\qquad \operatorname{rank}D_g=k.
$$
Set $A=13858/3$, $t=\|g^{\otimes3}f-f\|$, $q=9626/20787$, $B=3718^2(1-q)/(3\cdot282^2)=228231289/7336089$. The continuous version of (3) in StateCheck gives
$$
 k\ge\|D_g\|_{\rm HS}^2\ge B\frac{t^2}{A}\left(1-\frac{t^2}{4An}\right).
$$
Indeed $a=1-t^2/(2An)\ge0$ and the continuous count is exactly $\|D_g\|_{\rm HS}^2$. The right side increases up to $t^2=2An$. At $R^2=251472/131$ it exceeds $12.92$. Thus $k\le12$ implies $t<R$.

FirstOrbit gives a path from $g$ to a stabilizer of $f$ of Frobenius length at most
$$
 \frac{R}{78\sqrt2}\arcsin(t/R)\le \frac{\pi t}{156\sqrt2}.
$$
At the stabilizer the exterior action preserves $Q$. Along the path, an instantaneous skew velocity $H$ induces exterior operator norm at most $2\|H\|_{\rm op}\le\sqrt2\|H\|_{\rm HS}$. Hence $\|D_g\|_{\rm op}\le\pi t/156$. If $t>0$, dividing the two bounds by $t^2$ yields
$$
 0.0067 < \frac BA\left(1-\frac{R^2}{4An}\right)
 \le k\frac{\pi^2}{156^2}\le12\frac{\pi^2}{156^2}<0.0049,
$$
a contradiction. Thus the trial sign in the better orientation is itself exact. This argument uses the integer rank bound a second time. A small sum of squared principal-angle terms alone does not supply it.

## 4. Dimension of the exceptional set

Here is an optional stronger dimension estimate under the four trace laws. For the splittings in StateCheck with $k\le3732$, the real dimension is at most **13,612,004** in a Grassmannian of dimension **9,690,710,016**. This is an upper bound only. It gives no existence statement.

For a skew velocity $H$ let $\rho(H)$ be its exterior derivative, $\beta(H)S=[H,S]$ on symmetric matrices, $J$ projection onto the slices, and $D(H)=(I-Q)\rho(H)Q$. Differentiating the equivariant rearrangement from StateCheck §7 and using the same gap gives
$$
 \|D(H)\|_{\rm HS}^2\ge \frac{3718^2}{3\cdot282^2}\|(I-J)\beta(H)J\|_{\rm HS}^2 .
$$
Indeed each commutator norm counts the two off-diagonal blocks, and the squared symmetric rearrangement norm is three times the squared exterior norm. With $K(H)=\sum_iF_iHF_i$,
$$
 \|(I-J)\beta(H)J\|_{\rm HS}^2
 =2\|H\|^2-2\langle H,K(H)\rangle/A-4\|K(H)\|^2/A^2 .
$$
Expand the norms of $[H,F_i]$ using $\sum F_i^2=AI$ and subtract their slice projections using $\langle[H,F_i],F_j\rangle=-2K(H)_{ij}$. The skew eigenvalues $-1/3,845/3$ give $\|D(H)\|^2\ge\eta\|H\|^2$, with $\eta=400882196/3713329>107.95$.

On a smooth stratum of constant $k$, put $X=T\ker(D_g|_L)\subset L$ and $Y=\operatorname{im}D_g\subset L^\perp$. Their codimension and dimension in the respective spaces are both $k$. A path with $H=\dot g g^t$ differentiates $D_g$ to $(I-Q)\rho(H)TQ$. The derivative of a constant-rank map sends its kernel into its image, as one sees by differentiating a moving kernel basis. Therefore $D(H)X\subset Y$. Its squared norm is bounded by the sum of the squared norms of its $k$ columns on $L\ominus X$ and its $k$ rows on $Y$.

Sum over a Frobenius-orthonormal basis of the tangent velocities and extend that basis to all skew matrices for the upper bound. For every unit bivector $v$ the full sum of $\|\rho(H)v\|^2$ is $n-2$. Indeed for the elementary skew rotations divided by $\sqrt2$, the sum of the negative squared operators is diagonal on coordinate bivectors, with $2(n-2)$ contributions of $1/2$ each. This bounds each of the designated row and column sums, giving
$$
 \eta\,\dim(\text{stratum})\le2k(n-2).
$$
The sign parametrization of the Grassmannian is an immersion. Taking the integer part at $k=3732$ proves the stated bound.
