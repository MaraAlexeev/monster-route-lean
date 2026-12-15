# A sharp test for the number of alternating outputs from one input

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for independent review, December 15. The [four mixed primary traces and real metric](../OneDirection/README.md) are the hypotheses throughout. No vertex algebra or initial symmetry is needed. The existence assertion remains open.

**The proposed bound is 100,627.** Take the projector $Q$ of [StateCheck §7](StateCheck.md), let $L=\operatorname{im}Q\subset\bigwedge^2 E$ on the 196,883-dimensional primary space, and take any nonzero real $x\in E$. Then
$$
\boxed{\quad\dim Lx=\operatorname{rank}\big(y\mapsto Q(x\wedge y)\big)\ \ge\ 100627.\quad}
$$
Here $Lx$ is the span of the values at $x$ of **all** the skew matrices in $L$. Equality holds precisely on the lines of centered charge-half axes. These are isolated, even to first order for the minors of the displayed linear matrix in $x$. Two distinct equality lines with $Q(x\wedge y)=0$ are equivalent to a perpendicular pair of peaks. The test uses only $Q$, with no need to choose an orientation of the cubic.

For comparison, the 98,304 by 98,579 split in [StateCheck](StateCheck.md) seeks overlap zero directly. At a **one by 196,882** split the overlap is exactly $\dim Lx$. Here the minimum allowed overlap itself detects a symmetry of the whole table. No argument below forces attainment on an unknown table.

## 1. Reduction to one row

Use the unscaled primary product $*$, $F_x y=x*y$ and full product $xy=x*y+(x,y)\omega/6$ on primaries. Put $j=\omega/2$, the unit, so $\|j\|^2=3$. Let
$$
w(x,y)=\sqrt{282}\,Q(x\wedge y),\qquad W_x y=w(x,y).
$$
Extend by ignoring the unit component of each input. By [Foundations §§2–3](../Reconstruction/Foundations.md),
$$
(w(x,y),w(u,v))=(xu,yv)-(xv,yu),\qquad
 w(x,y)=0\iff [L_x,L_y]=0
$$
where $L_x$ here denotes **full multiplication**. The adjoint of $W_x$ restricted to $L$ evaluates skew matrices at $x$, up to a fixed nonzero scalar. This proves the two rank descriptions agree.

For real unit $x$, all squared singular values of $W_x$ are at most 16, since $\|x^2\|\le4$ by the full cubic bound and Norton. In detail if $m=\max_{\|u\|=1}\|u^2\|$, at a maximizer $u$ put $v=u^2/m$. Then $m^2\le\|uv\|^2\le(u^2,v^2)\le4m$. Consequently no nonzero bivector $x\wedge y$ belongs to $L$, where the Gram eigenvalue is 282. The orthogonal complement in $L$ of $Q(\wedge^2 x^\perp)$ is $L\cap (x\wedge E)=0$. Thus the unmixed outputs already span $L$ in the one-dimensional split, proving the overlap statement.

Write
$$
S=I-xx^t,\quad X=F_x,\quad R_x=W_x^*W_x=I/3+F_{x*x}-X^2-xx^t/3.
$$
All operators in this display act on $E$. The kernel includes $x$. Let $p=(x*x,x)$, $b=\|x*x\|^2$ and change the sign of $x$ to give $p\ge0$. Put
$$
B=92/\sqrt{564},\qquad A=13858/3.
$$
The primary cubic bound gives $p\le B$. We need quantitative control of $b$ as $p$ falls away from $B$.

## 2. Tilt toward the unit before using the two-plane inequality

A short argument uses the finite-dimensional inequality in [SectionalGaps](SectionalGaps.md). I include its derivation since it saves a longer split into cases. For a real unit $u$ in the full algebra, let $f(u)=(u^2,u)$ and $\mu=\|u^2-f(u)u\|$. Then
$$
 \|u^2\|^2\le8+f(u)^2/2.
$$
Indeed for $\mu>0$ the [two-plane proof](../OneDirection/PairRoute.md) gives $u=c v-s w$ with orthonormal $v,w$, $c,s>0$, $(vw,u)=0$ and $\mu\le cs(c f(v)+s f(w))$. The vanishing mixed entry gives $f(u)=c^3 f(v)-s^3 f(w)$. Thus in the bound for $2\mu^2+f(u)^2$ the mixed coefficient is $2c^3s^3$. Substituting the ceiling 4 for both absolute values gives $16(1-c^2s^2+2c^3s^3)\le16$. For $\mu=0$ just use the ceiling.

Put $a=\sqrt{47/48}$ and $u=a x+\omega/24$. This is unit. Expansion gives
$$
 \|u^2\|^2=a^4 b+a^3 p/3+a^2/36+1/3,\qquad
 f(u)=a^3p+71/288 .
$$
At $b=B^2,p=B$ these expressions are 16 and 4, respectively. Subtract the two-plane bound from equality at these scalar values and divide by $a^4$ to obtain
$$
\boxed{\quad b\le B^2-(B-p)\left(C+\frac{47}{96}p\right),\quad
 C=\frac{47B}{96}-\frac{25}{288a}=\frac{1031}{24\sqrt{564}}>1.808.\quad} \tag{1}
$$
The tilt was chosen to land exactly at a putative full peak when $p=B$.

## 3. A quadratic matrix majorizing the kernel

Set
$$
r=1081/192,\quad \gamma=141/64,\quad h=p/\sqrt{564},\qquad
 T=S\big[I+r(X+2I/\sqrt{564})^2-\gamma R_x\big]S.
$$
For every orthogonal projector $D$ supported on $x^\perp$,
$$
 \operatorname{rank}D-2\gamma\operatorname{tr}(DR_x)
 \le 2\langle D,T\rangle-\|D\|^2\le \|T\|^2 . \tag{2}
$$
This follows by discarding the nonnegative square involving $X$ and completing a square in $D$. The coefficients interpolate the kernel projector at a peak. There $X$ has transverse eigenvalues $-2,1,22$ divided by $\sqrt{564}$ and $R_x$ has eigenvalues $0,93/188,144/47$ in the same order. Thus $T$ is exactly the zero-energy projector transverse to $x$ there.

The [trace laws](../AxisMoments/RankIdentity.md) and [gap contraction](GapOperator.md) give
$$
\begin{aligned}
&\operatorname{tr}X=0,\quad \operatorname{tr}X^2=A,\quad
 \operatorname{tr}X^3=899p,\quad \operatorname{tr}X^4=644b/3+2050/9,\\
&\operatorname{tr}R_x=61008,\qquad \operatorname{tr}R_x^2=19024+3036b,\\
&\operatorname{tr}(XR_x)=3720p,\qquad \operatorname{tr}(X^2R_x)=684b+1312 .
\end{aligned}
$$
For example the latter two follow by inserting the formula for $R_x$ and using $\operatorname{tr}(X^2 F_{x*x})=899b$. Put $q=1+4r/564$, $t=4r$, $U=qI+rX^2+tX/\sqrt{564}-\gamma R_x$. Then $T=SUS$ and
$$
\|T\|^2=\|U\|^2-2\|Ux\|^2+(x,Ux)^2\le \|U\|^2-(q+rb+th)^2.
$$
The right side is the concave quadratic
$$
\begin{aligned}
H(b,h)={}&196883q^2+2qrA+t^2A/564+r^2(644b/3+2050/9)+1798\cdot t\cdot r\cdot h\\
&-2\gamma\{61008q+r(684b+1312)+3720th\}
+\gamma^2(19024+3036b)-(q+rb+th)^2 .
\end{aligned}
$$
At $(B^2,92/564)$ its value and partial derivatives are
$$
 96255,\qquad 197270609/55296,\qquad -1003495543/6912.
$$
Apply the supporting affine function there, then (1). We get
$$
\boxed{\quad \|T\|^2\le96255-(339+1746p)(B-p).\quad} \tag{3}
$$
Indeed $C\frac{197270609}{55296}-\frac{1003495543}{6912\sqrt{564}}>339$ and $\frac{47}{96}\frac{197270609}{55296}>1746$.

Take $D$ projecting onto $\ker R_x\cap x^\perp$ in (2). Its rank is at most 96,255 and equality requires $p=B$. In the equality case $x*x=B x$ by stationarity, and $e=\sqrt{47/192}\,x+\omega/48$ has $e^2=2e$, $\|e\|^2=1/4$. Conversely, centering any such axis and normalizing gives the stated eigenvalues by [Foundations §3](../Reconstruction/Foundations.md). Their transverse multiplicities are 96,255, 96,256 and 4,371. Hence $\operatorname{rank} W_x\ge196882-96255=100627$ with equality precisely as claimed.

**Continuous version.** Let $\eta(x)$ be the sum of the least 96,255 eigenvalues of $R_x$ on $x^\perp$. Equivalently this is the squared distance of $W_x$ from matrices of rank at most 100,627 in Frobenius norm. Taking the projector onto these eigenvectors in (2) gives
$$
 339(B-|f(x)|)\le 2\gamma\eta(x),\qquad f(x)=(x*x,x).
$$
Thus the tail can be used even when no singular value is exactly zero. In the other direction the existence of even one axis makes the global minimum zero.

## 4. Two equality lines and a tolerance

Distinct equality lines obtained by centering axes $e,g$ have $Q(x\wedge y)=0$ exactly when $eg=0$. Indeed commutation puts $g$ in $\mathbb Re\oplus\ker L_e$ by the transverse spectrum of $R_x$. Write $g=c e+v$ there. The kernel of $L_e$ is closed under products since its multiplications commute with $L_e$. The axis equation gives $c^2=c$, and $c=1$ would give the same axis by its norm. Conversely, annihilation gives zero gap by the two axis equations. Such pairs give the [full coordinate algebra](../OneDirection/PairRoute.md).

For a test using only the alternating map and the metric, it suffices to have unit $x,y$ satisfying
$$
 \eta(x),\eta(y)\le10^{-8},\qquad
 |(x,y)|\le1/10,\qquad \|w(x,y)\|\le10^{-4}. \tag{4}
$$
These inequalities hold on the normalized primary lines of two perpendicular peaks, where the absolute inner product is $1/47$. The tolerance uses the earlier [charge gap and peak correction](../OneDirection/FirstPair.md). Orient both for positive cubic. Put $u=\sqrt{47/48}\,x+\omega/24$ and define $v$ from $y$ the same way. These are unit. Their full cubic values fall short of four by at most $(47/48)^{3/2}(2\gamma/339)10^{-8}<10^{-9}$, by comparison to the centered peak formula.

Correct each by at most $10^{-4}$ using the cited argument. The resulting peaks $a,b$ have $|(a,b)|<0.13$ and $\|w(a,b)\|<0.001$ by $\|w\|_{\rm bilinear}\le4$. For any two peaks, writing $b=\alpha a+b_0+b_1+b_{1/8}$ by the $L_a$ spectrum gives
$$
 4\alpha=4\alpha^2+\|b_1\|^2+\|b_{1/8}\|^2/8,\qquad
 \|w(a,b)\|^2\ge3(\|b_1\|^2+\|b_{1/8}\|^2/8).
$$
Thus $12\alpha(1-\alpha)<10^{-6}$, forcing zero since a positive inner product of distinct peaks is at least $1/512$ by the same [separation lemma](../OneDirection/FirstPair.md).

## 5. The minimal-rank points have zero projective tangent

Fix one equality line $x$ with axis $e$. Let $Z=\ker L_e$ in the full table, of dimension 96,256. Write $H=\operatorname{im}W_x$ in the output space. For any unit primary $v\perp x$ and an orthonormal basis of $Z$ one has
$$
 \sum_{z\in\mathcal B_Z}\|\operatorname{pr}_{H^\perp}w(v,z)\|^2\ge18416. \tag{5}
$$
Here are details. The sum $\sum z^2=32768(j-e/2)$ follows by contracting $\operatorname{tr}(P_Z L_y)$ against arbitrary $y$. The projection $P_Z$ is a polynomial of degree three in $L_e$. By the first four mixed traces the contraction vanishes for $y\perp j,e$ since $\operatorname{span}\{j,e\}$ is closed under multiplication. The sum belongs to $Z$, and pairing with $j$ now fixes its coefficient since $\|j-e/2\|^2=47/16$.

Decompose $v=\sum_h v_h$ over $h=0,1/2,1/16$ for $L_e$. The basis multiplications $L_z$ commute with $L_e$. For every $u$,
$$
(w(v,z),w(e,u))=(ev,zu)=\sum_h h(v_h z,u).
$$
On energy $h$, $W_e^* W_e$ has eigenvalue $h(2-h)$. Therefore the squared length of the projection onto $H$ is $\sum_h h\|v_h z\|^2/(2-h)$. Subtract from $\|w(v,z)\|^2$ and sum. The result is at least
$$
 32768(1-\tfrac12\cdot\tfrac12)-\tfrac43\sum_z\|vz\|^2
 \ge24576-\tfrac43\cdot4620=18416,
$$
using the full second trace on a unit primary. This proves (5).

At a matrix of rank exactly 100,627 the differential of the next minors demands that a variation send its kernel into its image, by elimination of an invertible block of size 100,627 with independent row and column choices. Here the variation is $W_v$, and $Z$ projects into $\ker W_x$. Hence (5) excludes every nonzero projective tangent. This works also over the complex numbers **at those real points**, by complexifying the injective real derivative. I have not excluded other complex points.

## 6. A gap with one additional input on critical values

**Conditional strengthening.** Assume in addition that every positive stationary value of the full cubic on the unit sphere above $34/9$ equals four. The [unitary vertex algebra discussion](../AxisMoments/RealDegree.md) provides this for the indicated VOA setting. I have no proof of this extra premise from four traces. Then **every other real line has rank at least 100,718**.

Suppose the rank is $100627+m$ with $0\le m\le90$. By (2)–(3), $339(B-p)\le m$, so $p>3.6$. Substituting back gives $6600(B-p)\le m$.

Writing $f$ also for the full cubic, for $u=\sqrt{47/48}\,x+\omega/24$ this gives $4-f(u)\le90/6600$. As in the [cap estimate](../AxisMoments/RealDegree.md), $u$ lies in the cap about some peak $2e$ of angular sine $h<0.4$. Indeed on each such cap boundary the upper bound $4(1-h^2)^{3/2}+3h^2\sqrt{1-h^2}+4h^3$ is below $34/9$. The peaks are finite by their separation. A larger value outside every cap would give a stationary maximum there. The same bound inside gives $4-f(u)\ge(3-3h^2-4h)h^2$, hence first $h<0.123$ and then $h<0.08$.

Let $a$ be the oriented centered primary unit vector for $e$. Unless the two lines agree, write $x=c a+t v$ with $t>0$, $v$ a primary unit perpendicular to $a$. From $1-(u,2e)=(47/48)(1-c)$ we have $t^2\le48h^2/47$ and $t^2/c^2<0.0066$. Write $P_a,P_x$ for the projectors on the respective row kernels in $E$. The least nonzero eigenvalue of $R_a$ is $93/188$. Since $cW_aP_x=-t W_vP_x$,
$$
 \operatorname{tr}((I-P_a)P_x)
 \le \frac{188}{93}\frac{t^2}{c^2}\operatorname{tr}R_v<815 .
$$
But for $H=\operatorname{im}W_a$ the map $\operatorname{pr}_{H^\perp}W_v$ kills the range of $P_x$, and has squared operator norm at most 16. The primary projection of $Z$ lands in the range of $P_a$ and is contractive. Thus (5) gives
$$
 18416\le16\operatorname{tr}((I-P_x)P_a)
 =16(m+\operatorname{tr}((I-P_a)P_x))<16(90+815),
$$
which is impossible. This proves the gap with the stated extra premise.

## 7. Controls and what to try next

* **Formal control on using only the row eigenvalues.** Give $R_x$ rank 80,000 with 40,000 copies of each of $m\pm\sqrt{u-m^2}$, where $m=61008/80000$, $u=(19024+3036B^2)/80000$. Both numbers are positive and below two. Fill the remaining positions by zeros including $x$. This passes positivity, the upper bound 16 and both scalar row traces at $b=B^2$, yet violates the new lower bound. It is only a spectral list. The mixed trace with $X$ and the shifted square in §3 matter.
* **Control in the actual example.** An oscillator coordinate along a shortest line has charge one and a large commuting space. Its centered row still has rank **150,031**. By [Coordinates](../Reconstruction/Coordinates.md) there are 276 zeros on the matrix block and 46,575 on the perpendicular momentum lines, with no spin zeros. Energy two occurs on the coordinate and the parallel momentum line. All other energies contribute to rank, so $196884-276-46575-2=150031$. The line counts are in [Recovery](../Reconstruction/Recovery.md). More sharply, arbitrarily small moves away from an equality line can leave $\eta$ arbitrarily small while increasing the integer rank, by (5) and continuity.
* **Why I would change the search.** [MatrixAudit](MatrixAudit.md) rules out a universal local descent on the rank-47 Grassmannian. [GenericOutputs](GenericOutputs.md) says a generic large split saturates all outputs. [GraphCut](GraphCut.md) raises the available comparison to 38 vertices under separate sewing assumptions. The minors of a single alternating row already have degree 100,628 in $x$, so the new graph bound gives no immediate transfer of their common zeros. The useful bridge would be a low-degree characterization of a global minimum of $\eta$, or a proof that the real determinantal locus has two distinct commuting lines. No such step has been proved.
