# Test the output killed at the antipodal saddle

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for review, December 15. Use the positive real table and four mixed traces of [Foundations](../Reconstruction/Foundations.md), with $W,T,\Pi$ as in [GlobalSeven](GlobalSeven.md) and [SixthAudit](SixthAudit.md). Only the last control uses VOA fusion.

**Recommendation.** Test the commutator image at the global second-eigenvalue maximum. A specific output there must vanish under transport. If it vanishes already before transport, a proper stress splits again. Otherwise it supplies a joint eigenvector for two explicit operators on the commutator space. This gets to a precisely located obstruction with no low-charge hypothesis. I cannot yet eliminate that obstruction. The first split into three pieces would still leave the first Ising axis open.

## 1. A forced collision

By [Antipodal](Antipodal.md), [Half](Half.md) and [MixedJointReview](MixedJointReview.md) we can take a unit $x$ with
$$
 p=x^2,\quad xp=u x,\quad p\notin\mathbb R x,\qquad
 u=\|p\|^2=\left(\max_{\|y\|=1}\lambda_2(L_y)\right)^2>14/25 .
$$
Here $\lambda_2$ counts the second largest eigenvalue with multiplicity. Write $X=L_x,\ Y=L_p$, $H=\operatorname{im}W_x$. The space $\langle x,p\rangle$ carries both exceptional eigenvalues $\pm\sqrt u$ of $X$. On its perpendicular $X^2\le uI/3$. Also $j,x,p$ are independent, since $p=a j+b x$ would give $b=0,\ a=u=1/3$.

Set
$$
 Z=W_xp,\qquad d=p^2-up,\qquad \delta=\|Z\|^2=(d,p).
$$
Transport on full inputs gives the exact identities
$$
 T_x Z=W_p p+W_x(xp)=0,\qquad
 W_x^*Z=(Y-X^2)p=d,\qquad
 T_p Z=2uZ+W_xd=(2uI+W_xW_x^*)Z.
$$
If $Z=0$, then $s=2p/u$ is a stress of charge $8/u<24$, and $x,p$ both have energy two there. [CommutingRank](CommutingRank.md) splits this endpoint, leaving the nonzero $\omega-s$. Conversely $d=0$ gives $Z=0$.

**Unless a three-piece split already exists, $H\cap\ker T_x$ has dimension exactly one and is spanned by $Z\ne0$.** Indeed $W_x^*W_p=L_{xp}-YX$ by the exterior pairing. Thus
$$
 W_x^*T_xW_x=X(uI-X^2).
$$
The exceptional eigenvalue gap now gives
$$
 \ker(T_xW_x)=\langle x,p\rangle+(\ker X\cap\ker W_p).
$$
To see this, subtract the $x,p$ components from a vector in the kernel. The remainder lies in $\ker X$, where $T_xW_x=W_p$. In the absence of three pieces, $\ker W_p=\langle j,p\rangle$ by CommutingRank. Its intersection with $\ker X$ is $\mathbb R(j-p/u)$ and contributes no new image line. Thus **either zero or at least two dimensions** in the intersection suffices for a split.

### A one-input version away from the saddle

For any $a$ with $W_a a^2=0$, the cyclic space $D=\operatorname{span}\{L_a^k j:k\ge0\}$ is already an associative subalgebra and all its multiplications commute on the full table. Indeed $R=L_{a^2}-L_a^2$ commutes with $L_a$ and kills $j$, hence kills $D$. Thus $W_aD=0$ and $L_v$ commutes with $L_a$ for $v\in D$. In particular $(L_a^i j)(L_a^k j)=L_a^{i+k} j$. Associativity makes every Norton gap in $D$ zero, giving full commutation. The projections of $j$ to the distinct $L_a$ eigenspaces are polynomial multiples of $j$ by interpolation. The nonzero projections are orthogonal idempotents summing to $j$ and form a basis of $D$.

Consequently the maximum number of pieces is exactly the most distinct eigenspaces of $L_a$ hit by $j$ at a zero of the single cubic map $a\mapsto W_a a^2$. Conversely take distinct coefficients on the idempotents of any splitting. Along $\dot a=a^2$ this cubic output satisfies $\dot Z=2T_a Z$ by transport. Its zero set is invariant and cannot be entered in finite time from outside. In particular one must find a zero with at least three active eigenvalues, beyond the automatic stationary two-space.

## 2. What to test on the exceptional line

Put $t=(x,j)/3$, $M=W_xW_x^*$. In the case $Z\ne0$ the two [mixed sixth identities](GlobalSeven.md) become **vector equations**:
$$
\begin{aligned}
 564\Pi\{X^2,Z\}&=(8+34u+576t^2)Z+58MZ,\\
 564\Pi(XZX)&=(4-10u+288t^2)Z-34MZ .
\end{aligned}
$$
Here the braces add the two orders. For the centered input $x-tj$, substitute $I_x=(1-3t^2)I$, $U=T_p-2tT_x+(6t^2-1)I$ and $A=(T_x-3tI)^2$ in GlobalSeven (2). To get the first full operator add $2M/3+208t(T_x-3tI)+1128t^2 I$ in units of 564. For the second add $104t(T_x-3tI)+564t^2I$. Finally use §1.

Consequently the compression to $\mathcal L$ of the positive operator
$$
   B\longmapsto17\{X^2,B\}+29XBX
$$
must have eigenvalue $(252+288u+18144t^2)/564$ **on that same line**. Positivity follows entrywise in the $X$ basis from $17(a^2+b^2)+29ab\ge0$. For another test, if $T_p Z$ stays on this line then with $r=\|d\|^2/\delta$ we get $W_x(d-rp)=0$. Unless $p^2\in\langle j,x,p\rangle$ this already supplies two independent commuting primaries by centering $x,d-rp$. Thus to avoid splitting under invariance of the line, the entire three-space must close.

## 3. Both controls matter

* **Perpendicular Ising pair.** Take $x=\sqrt2(e-f)$, $p=4(e+f)$, $u=8$. In this case the intersection is zero with a margin. Indeed
$$
 W_x^*T_x^2W_x=L_{p^2}-Y^2+2uX^2-XYX-X^4
$$
by squaring $T_x W_x=W_p+W_x X$. Here $p^2=up$. On the [transverse joint levels](RowMotion.md) write $a=\sqrt2(h-k)$, $b=4(h+k)$, so $b\le4$. The last operator is $b(u-b)+a^2(2u-b-a^2)\ge4(b-a^2)$ since $a^2\le b$. Both sides vanish on $e,f$. Thus $\|T_x V\|\ge2\|V\|$ on $H$.
* **Actual 2A triple.** Use [Tricritical](Tricritical.md) and [TriAudit](TriAudit.md). Let $e,b$ be its perpendicular Ising and tricritical stresses and $x$ its unit joint $(1/2,3/2)$ vector. Then
$$
 p=2e+30b/7,\quad u=52/7,\quad \delta=192/49,\qquad
 d-(36/7)p=-(120/7)(e+b).
$$
Since $x$ is supported on $e+b$, $W_x(e+b)=0$. Thus $T_p Z=20Z$ and the last test in §2 finds the split directly. The intersection is exactly one line. Indeed $\ker W_p$ consists of the two stress lines and the shared zero space, by $W_p^* W_p=L_{p^2}-Y^2$ on joint levels. This is a variance with distinct values $4,60/7,0$ and weights $h/2,k/2,1-(h+k)/2$. The shared zero space is killed by $W_x$, and the two stress lines give only one image direction. The gap for $X$ needed in §1 follows below.

**The second example is even a strict local maximum of $\lambda_2$ on the full sphere at $p/\sqrt u$.** Here are details to make it a useful stop test. Off $\langle e,b,x\rangle$ one has $Y+2X^2<uI$. On $b$-energies at most $1/10$ this follows from $Y\le10/7$ and Norton $X^2\le Y$. At $7/16$ the $e$-energy is $1/16$ by parity, giving $Y=2$. At $3/5$ one has $Y\le25/7$ and $X$ maps to the $1/10$ block by simple-current fusion. Hence $X^2\le10/7$ on the $3/5$ block by transposition. These exhaust the transverse levels. They reduce $X^2$ by the same fusion permutation. On $\langle e,b\rangle\ominus\mathbb R p$ the operator $X$ is zero.

The simple second eigenvalue of $Y$ is $u$ on $x$, below $60/7$ on $b$. Its derivative on the unit sphere at $p/\sqrt u$ vanishes because $x^2=p$. The spherical Hessian there, divided by $\sqrt u$, is
$$
 -I+2X(uI-Y)^{-1}_{x^\perp}X
$$
as a form on $p^\perp$, by differentiating the normalized eigenvector once. Off the three-space this is negative definite by the preceding bound and the Schur complement. Inside it the correction vanishes on the line perpendicular to $p$ in $\langle e,b\rangle$. On $x$ the half-correction is $(p,(uI-Y)^{-1}_{x^\perp}p)=7/24-45/8<0$. This proves the strict local assertion. The known perpendicular pair elsewhere wins globally.

**Even adjoining the unit and forming every iterated product of this $x$ misses the better global value.** All such directions lie in $S+\mathbb R f$ where $S=\langle e,b,x\rangle$ and $f=\omega-e-b$ kills $S$. Every two-plane in $S$ meets the primary plane of $S$, on whose unit circle $\|w^2\|^2=52/7$ by [LargeKernels §3](LargeKernels.md). Hence for every unit $y\in S+\mathbb R f$ the second eigenvalue on $S$ is at most $\sqrt{52/7}$ by testing that intersection. On $S^\perp$, for any unit $w$ the squared length of the projection of $w^2$ to $S+\mathbb R f$ is
$$
 4(ew,w)^2+\tfrac{20}7(bw,w)^2+(Xw,w)^2+\tfrac5{57}(fw,w)^2
 \ \le\ 1+36/35+52/21+20/57<52/7.
$$
Thus the entire transverse spectrum also lies below the threshold. The control passes every finite-displacement test confined to that subalgebra.

## 4. Decision

Use global maximality next. For every real two-plane $U$ in the full algebra the convex hull of the unit squares $\{w^2:w\in U,\ \|w\|=1\}$ must meet the closed ball of radius $\sqrt u$. Otherwise its nearest point, normalized, tests above $\sqrt u$ on the whole circle, contradicting the definition of $\lambda_2$. The converse follows from the leading two-plane. Equivalently for an orthonormal basis $a,b$ of $U$ one can choose $0\le s\le1$ and $q^2\le s(1-s)$ so that
$$
 \|s a^2+2q ab+(1-s)b^2\|^2\le u ,
$$
by diagonalizing the trace-one coefficient matrix. Look for a violating plane using transverse singular directions of $Z=[X,Y]/\sqrt{564}$, retaining the vector equations of §2. Alternatively force $W_x(d-rp)=0$ with $d-rp\notin\langle j,x\rangle$. This disjunction is the first unproved step.

**Stop rule.** Require a proposed global exclusion to detect the 2A example first, or explicitly use the absence of any split to rule it out. Its strict Hessian, line dimension and spectral tests inside $S+\mathbb R f$ cannot do so. Stop if an argument discards the transverse data and recovers only those conditions. Further [coupled-row](CoupledRows.md) exclusions still begin with a tricritical stress. The [strict Norton example](../AxisMoments/StrictNorton.md) violates the mixed trace laws and rules out replacing them by positivity and topology of the singular squares alone.
