# Review of the one-input rank bound

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, December 15. **Pass for the sharp real bound 100,627** in [GlobalPI](GlobalPI.md), the equality criterion, the commuting-pair test and the zero projective tangent at each real equality point. I found no counterexample or missing commutation hypothesis. Whether every table has a row of rank exactly 100,627 remains open. The tolerance uses the separate charge-gap result. The larger rank gap in §6 requires its extra hypothesis. Below I give a proposed improvement of that conditional gap to **101,628**, with a weaker critical-value hypothesis.

## Audit of the sharp bound

I used the four mixed identities in [Recovery](../Reconstruction/Recovery.md) and the consequences in [Foundations](../Reconstruction/Foundations.md), including the full cubic ceiling and charge-half spectrum. I did not re-audit the earlier graph contraction proving the repeated fifth trace.

* With the exterior metric making $e_i\wedge e_j$ unit for $i<j$, the projection is $Q=R/282$. For unit $x$, compressing $R$ to $x\wedge x^\perp$ gives $W_x^*W_x$ on $x^\perp$. Its norm is at most 16, so this subspace has zero intersection with $\operatorname{im}Q$. This justifies the overlap assertion. There is no factor of two in the row Gram law.
* In the two-plane calculation, $(vw,u)=0$ cancels both mixed terms of the cubic together. The upper bound used before squaring is nonnegative since it dominates $\mu>0$. The resulting mixed coefficient is $+2c^3s^3$. For the tilt, $\sqrt{564}=24a$, and $u^2=a^2(x*x)+ax/6+j/3$. In particular $f(u)\le4$ already yields $p\le B$. I would state this here to avoid requiring a separate primary cubic theorem. Subtracting the two scalar bounds at $p=B$ gives (1) with the displayed sign.
* Put $Y=F_{x*x}$. Then $R_x=S/3+Y-X^2$. In its squared trace the terms $-2b/3$ from $SY$ and $+2b/3$ from $SX^2$ cancel. Directly,
$$
\operatorname{tr}R_x^2=\frac{196882}{9}-\frac{2A}{3}+\frac{2050}{9}
 +\left(A+\frac{644}{3}-1798\right)b=19024+3036b .
$$
The other two traces are $(A-899-1/3)p=3720p$ and $A/3-2050/9+(899-644/3-1/3)b=1312+684b$. No spectral theorem for the gap transformation is needed.
* For any indicated $D$ the exact difference between the final and initial expressions in (2) is
$$
\|T-D\|_{\rm F}^2+2r\|(X+2I/\sqrt{564})D\|_{\rm F}^2 .
$$
This works for a noninvariant kernel or low spectral space of $R_x$. In particular the proof never needs $X$ and $R_x$ to commute. Compression to $x^\perp$ loses exactly $(x,Ux)^2+2\|SUx\|^2$ from $\|U\|_{\rm F}^2$.
* Independent rational substitution gives $H_*=96255$ and the derivatives printed in §3. The full remainder from the tangent plane is $-(r(b-B^2)+t(h-92/564))^2$. The two loss coefficients before rounding down are
$$
\frac{10714853623}{1327104\sqrt{564}}>339,\qquad
\frac{9271718623}{5308416}>1746 .
$$
The first is about $339.971$, so keep $C$ exact in this step. The rank subtraction uses the **transverse** nullity and removes $x$ only once. Equality forces $p=B$ and $x*x=Bx$. Conversely a centered oriented charge-half axis gives transverse nullity $96255$ and hence rank $100627$. The continuous tail includes one further zero if computed on all of $E$.

## Pair, tangent and controls

Commutation puts the second axis in the first axis line plus its full zero space. The zero space is closed, and a nonzero axis-line coefficient must equal one, exhausting the norm. The numerical correction in §4 works given [FirstPair](../OneDirection/FirstPair.md) and its gap input. The cubic deficit is below $1.26\cdot10^{-10}$. Correcting both unit inputs increases the alternating norm by at most $8\cdot10^{-4}$. I have not reverified the whole symmetry-correction argument behind that gap.

In §5 the full zero space $Z$ includes the complementary stress. Its orthogonal projection to $E$ has operator norm at most one and range in the primary kernel. The sum of squares is fixed by the trace contraction and $96256/(47/16)=32768$. The image projection subtracts exactly $\sum_h h\|zv_h\|^2/(2-h)$ since $L_z$ preserves the energies and $ze=0$. Thus the differential test and the value $18416$ hold, including for directions in the zero space. The real injectivity complexifies at those points. The oscillator control has $276+46575$ full zero energies and two top energies as claimed. The abstract two-value control has eigenvalues about $0.28746,1.23774$ and tests only the scalar data specified.

## Proposed stronger conditional gap

Assume every stationary value of the full unit cubic **above $77/20$** equals four. I obtain $m=0$ or $m\ge1001$ in the notation of §6. This uses two unconditional estimates.

**1. The squared operator norm of a unit row is at most eight.** For orthonormal $v,z$ write $M=(v^2+z^2)/2$, $D=(v^2-z^2)/2$, $N=vz$, $s=\|D\|^2+\|N\|^2$ and let $\Pi$ project to their input plane. For $p=v\cos\theta+z\sin\theta$ we have $p^2=M+D\cos2\theta+N\sin2\theta$. Invariance gives
$$
((M,v),(M,z))=((D,v)+(N,z),(N,v)-(D,z)),
$$
so $\|\Pi M\|^2\le2s$. Averaging over the circle yields
$$
\|w(v,z)\|^2+3s/2=\mathbb E\|p^2\|^2
\le8+\tfrac12\mathbb E\|\Pi p^2\|^2\le8+5s/4 .
$$
Alternation extends the estimate to arbitrary unit pairs. This uses only the finite-dimensional part of §2.

**2. The part of a transverse row landing in the peak image is small.** Keep $a$ centered primary unit, $e$ its axis, $H=\operatorname{im}W_e=\operatorname{im}W_a$, and $v\perp a$ primary unit. Then
$$
\|\operatorname{pr}_H W_v\|_{\rm F}^2
\le \frac{256}{31}\|W_e^*W_v\|_{\rm F}^2\le6400 .
$$
The first factor is the reciprocal of the smallest positive eigenvalue of $W_e^*W_e$. Work on the full algebra, extending rows by zero on the unit. The Gram identity gives $W_e^*W_v=L_{ev}-L_vL_e$. Put $\lambda=(ev,v)$ and $\nu=\|ev\|^2$. The mixed full traces give
$$
\operatorname{Tr}L_{ev}^2=4620\nu,\quad
\operatorname{Tr}L_{ev}L_vL_e=155\lambda+900\nu,\quad
\operatorname{Tr}L_e^2L_v^2=18+389\lambda+50\nu .
$$
For the last identity split $e=e_0+\omega/48$, use $e_0*e_0=23e_0/12$, $e_0*v=ev-v/24$ and the fourth full trace in [PairRoute §2](../OneDirection/PairRoute.md). Consequently the squared cross norm is $18+79\lambda+2870\nu\le775$ since the transverse energies are in $[0,1/2]$.

**Application.** Suppose $0\le m\le1000$. From (3), $d=B-p$ satisfies $(339+1746(B-d))d\le1000$. The concave left side exceeds 1000 at both $3/20$ and $B$, hence $d<3/20$. The tilt has $f(u)>77/20$. The same cap proof works at this threshold. On $0<h\le0.4$ the majorant $(4-h^2)\sqrt{1-h^2}+4h^3$ is decreasing and at $0.29$ is below $77/20$. Thus $h<0.29$ and $t^2/c^2<0.094$.

If the lines differ, $t>0$ and $W_vP_x$ lands in $H$ by $cW_aP_x=-tW_vP_x$. Estimate 2 gives
$$
\operatorname{tr}((I-P_a)P_x)\le\frac{188}{93}\frac{t^2}{c^2}\|\operatorname{pr}_H W_v\|_{\rm F}^2<1217 .
$$
But $\operatorname{pr}_{H^\perp}W_v$ kills $\operatorname{im}P_x$, so (5) and estimate 1 require
$$
18416\le 8\operatorname{tr}((I-P_x)P_a)<8(1000+1217)=17736 .
$$
This contradiction proves the proposed strengthening. The critical-value assumption enters only in finding the nearby axis. Without that assumption the last argument still excludes every other line with $m\le1000$ in the indicated neighborhood of each actual axis.
