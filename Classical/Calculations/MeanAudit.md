# Review of the saddle and the average of squares

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December. **Pass** for [SeventhPI](SeventhPI.md), [SaddleMean](SaddleMean.md), and [UniformMean](UniformMean.md). Below I give independent checks and two improvements. The sharp constant in the last bound of UniformMean is **141**. The equality test has a useful extra condition on the mean.

I take the four ordered mixed laws and the stated results of [GlobalSeven](GlobalSeven.md), [Half](Half.md) and [MixedJointReview](MixedJointReview.md) as inputs. The 2A example uses the given VOA labels, multiplicities and fusion. I do not need any VOA hypothesis for the operator calculations. I have not rechecked the older graph reduction in the proof of GlobalSeven.

## The shift on the full space

Let $Z$ have unit Hilbert–Schmidt norm in the commutator span. Write $y=y_0+t j$ with $y_0$ primary, $n=\|y\|^2$, $L=L_y$, $w=W_y^*Z=-\sqrt{564}Zy$, $m=\|w\|^2$, $B=\|LZ\|^2$, $E=(LZL,Z)$. Write $A=\sum_i(Z b_i)^2$ and use $c=(A,y)$ and $a=(A,y^2)$. The norm of $j$ is $\sqrt3$. In the splitting by its line the three nontrivial blocks of $L$ are
$$
 t,\qquad y_0/\sqrt3,\qquad F_{y_0}+t I.
$$
The primary block of $L^2$ has the extra $y_0y_0^*/3$, whereas $L Z L$ has no such term. In units of 564 this adds $2m/3$ to the equation for $2B$. At the operator level, compression of the extra anticommutator gives $2W_y W_y^*/3$ by polarization on the output. The $t$ corrections are $208t T_{y_0}+1128t^2 I$ and half that, respectively. On the right of GlobalSeven (2) the substitutions are
$$
 (n-3t^2)I,\quad T_{y^2}-2tT_y+(6t^2-n)I,\quad (T_y-3tI)^2 .
$$
These give exactly UniformMean (2). Substituting $T_xZ=0$ and $T_pZ=(2uI+W_xW_x^*)Z$ before pairing gives both vector equations of SeventhPI. In particular $17\cdot58-29\cdot34=0$ so the compressed eigenvalue applies to the actual line.

## Other checks on the saddle

* $W_x^*W_p z=-[L_p,L_z]x=(L_{xp}-YX)z$. Transport therefore gives $W_x^*T_xW_x=X(uI-X^2)$. In passing to the kernel, both exceptional directions already give zero under $T_xW_x$, so subtracting them is legal. The remaining directions are in $\ker X$ by the strict transverse gap and must be killed by $W_p$. The intersection of $\ker X$ with $\langle j,p\rangle$ here is only the line $j-p/u$, killed by $W_x$. If $Z=0$, $p^2=up$ and $2p/u$ has the asserted charge and two independent endpoint vectors. In the single-input argument the interpolation projections arise by ordinary self-adjoint spectral calculus. Their products follow by commuting each power vector's multiplication through $L_a^k$. Differentiation of $W_a a^2$ along $\dot a=a^2$ has its first term zero by skewness. This verifies the zero-set claim.
* For the unnormalized saddle output $Z=W_xp$, $W_p^* Z=-[X,Y]p=-Xd$. Polarized transport paired with $Z$ yields $2(xa,Xd)-u(a,d)+(ap,d)=(a,Kd)$. On a unit output, $(T_y Z,Z)=(141c-102t)/13$. Consequently $141A=34j+13Kd/\delta$ after normalization. The $j$ component uses $(Kd,j)=3\delta$. For the largest and second eigenvalue bounds on primary inputs one can optimize the scalar coordinate over a half-circle because the primary coefficient stays nonnegative. The mass of a top line in $ZZ^*/\delta$ is at most $q$ even at a tie. Removing the $j$ component gives precisely the additive 3 in SaddleMean (2). The stable rank substitution uses only the real six-point bound $G\le8$.
* The radial trace contribution in units of 564 is $2ur$. Off the radial line, removal of the positive pivot $v$ is justified by the index. Weighted Cauchy with the two positive denominators $2uU,\delta$ gives the claimed $2u+r$ upper bound on the sole other positive eigenvalue. The exact trace is the sum of $8+34u+576t^2+58r$, $136+104u+52r$ and $-564u$. This gives SaddleMean (3) with its stated signs. The small-defect limit uses $\|d\|^2=r\delta$, so the qualification on $r$ is necessary for the argument.
* The perpendicular pair control follows by expansion of $(W_p+W_xX)^*(W_p+W_xX)$. For the 2A triple I get $r=36/7$, $Xd=\delta x$, $Kd/\delta=10(e+b)$ and $T_p Z=20 Z$. In the transverse $3/5$ block the estimate by transposition uses the operator norm of the reverse $1/10$ block. Fusion makes $X^2$ block diagonal. Thus the Hessian comparison is strict there too. The exceptional resolvent pairing is $7/24-45/8$. The estimates for $S$ and $S^\perp$ combine because $S$ and its orthogonal complement reduce multiplication by every element of $S+\mathbb R f$. The plane criterion in §4 follows by separation using the closest point, and in reverse by taking a leading plane. This control still blocks an argument that uses only the local Hessian and generated algebra.

## A sharp inequality without averaging squares

On unit $Z$ the $5,17$ combination in UniformMean, retaining the discarded commutator norm, gives the exact identity
$$
 15228 B-108n =
 1215 t^2+144\|T_yZ+(27t/4)Z\|^2
 +4794\|[L,Z]\|^2-288m .
$$
Now $w$ is primary and
$$
 \sqrt{564}\,m=([L,L_w],Z)=(L_w,[L,Z]),\qquad
 \|L_w\|^2=4620 m .
$$
Cauchy gives $\|[L,Z]\|^2\ge(564/4620)m$. This more than pays the cost of $288m$. Thus
$$
 \boxed{141\|L_yZ\|^2\ge\|y\|^2}.
$$
Equality holds exactly for primary $y$ such that $[L_y,Z]=0$ and $T_y Z=0$. Indeed the commutation forces $Zy=0$ by evaluation on $j$.

Polarize GlobalSeven (3) in $y,z$ and pair with $Z$. Under these two vanishing conditions one gets $(T_{yz}Z,Z)=0$ for every $z$, hence **$Ay=(34/141)y$**. This also applies without requiring $y$ primary.

To see sharpness take any nonzero $Z$ spanned by commutators from one stress endpoint, then normalize. Every $y$ in the opposite endpoint commutes with those multiplications. For $a,b$ in the first endpoint, polarized transport gives $T_y W_a b=0$ since $W_y a=W_y b=W_y(ab)=0$ and $ya=yb=0$. For the actual 2A example $A=(34j+130(e+b))/141$, so the eigenvalue condition above makes the opposite endpoint necessary as well. Its primary part has dimension $48621-1$ by [LargeKernels](LargeKernels.md). This is the whole equality space in that example.

## A short stronger positive mean bound

Let $H=\|LZ+ZL\|^2/4$, $J=\|[L,Z]\|^2/4$, $\ell=141/13$ and $R=(\ell/2)\Pi(LZ+ZL)$. Thus $B=H+J$, $E=H-J$, $H\ge c^2$, $\|R\|^2\le\ell^2 H$. Add the two equations of UniformMean (2) with equal weights. The useful sign here is $564 J\ge (564^2/18480)m>12m$ when $m>0$. Substitution of $T_y Z=R-(102/13)tZ$ gives
$$
 a \ge \frac7{47}n+\frac{28}{13}H
       +\frac{432}{611}t^2-\frac{30}{13}tc
 \ge \frac7{47}n+\frac{13}{48}c^2 .
$$
This strictly improves both constants of UniformMean (1). I also reran its exact coefficient check. The positivity of the average gives no implication that an individual direction has a nonsingular square. The sharp equality example above already involves a split, and supplies no proof of equality elsewhere.


## Independent closure verification

**Pass** for [MeanClosure](MeanClosure.md). I reimplemented the Gram calculation in [mean_audit.py](mean_audit.py), using only standard Python, unscaled primary cubic tensors, and no imported evaluator. Running `python3 -B mean_audit.py` here reproduces all sixteen rational entries and checks the integer kernel vector $(13,-78,47,-572)$. I used both outer matrix orders, both terms of the anticommutator, the polynomial $(\mathcal K+I/3)/282$ directly on the inner skew input, and the polynomial for $54\Pi_G$ on the already symmetric output. The latter is
$$
 \mathcal K+7I/3-(13858/3+7/3)P_{\rm scalar}-(899+7/3)P_{\rm slice}.
$$
Each term has at most twelve cubic vertices. Deltas are removed by substituting indices. The shortest cycles are reduced directly by the ordered primary traces. The two- and three-cycle coefficients are $13858/3$ and $899$ in this scaling. Four-cycles have the two neighboring pair coefficients $496/3,965/9$ and the crossing coefficients $-116,40/3$ on the product and metric pairings respectively.

For girth five there is a short justification of termination. A cubic graph of girth at least six requires at least fourteen vertices by growing a tree of depth two from each end of an edge. At girth five take a pentagon. Its five neighbors outside it are distinct and have ten free incidences. At most two remaining vertices can accept only six of these, so some two outside neighbors are adjacent. Their attachment points on the pentagon have distance two by girth. Swapping one of these attachments with the intervening one creates a square. Adding both trace expressions cancels the alternating fifth remainder, using the repeated-input fifth by polarization. This leaves only lower terms and the graph with a square. All 49 pentagon calls in my cached calculation reduced this way.

For MeanClosure (2), the crossed contraction uses the cyclic order $p,r,s,q$ against $H_{qr}$. The two adjacent pairings give $(992/3)\mathcal K H+(1930/9)H$ together. The opposite pairing vanishes on the trace and product kernel. Substitution gives exactly $568(\mathcal K+7I/3)$, proving orthogonality by a sum of squares. The scalar row is zero when $Zx=0$. In §4 the primary and scalar projections of $y^2$ introduce only a multiple of $x$ and a scalar beyond $x*x$, so the commutation follows. The unit argument uses invertibility of $L_q$ restricted to the subalgebra, followed by positivity of $L_{j-q}$ on squares. This does give a proper unit and a split whenever a nonzero primary occurs.

## A stronger endpoint description

For unit $Z$ and arbitrary full $y$, pairing GlobalSeven (3) with $Z$ gives
$$
 27(T_{y^2}Z,Z)=564\|[L_y,Z]\|^2+9\|T_yZ\|^2-99\|W_y^*Z\|^2 .
$$
Using the eigenvalue condition proved above in the other direction therefore gives
$$
 \mathcal C_Z=\ker Z\ \cap\ \ker(L_A-(34/141)I).
$$
In fact if $q$ is the unit of the nonzero subalgebra $\mathcal C_Z$, then
$$
 \boxed{\mathcal C_Z=\{y:qy=y\}=B_2(2q).}
$$
For $qy=y$, commutation puts $Zy$ in the same endpoint. Pair polarized transport at $q,y$ with $Z$, letting the remaining input vary. Since $Zq=0$ and $T_q Z=0$, this gives
$$
 (T_y Z)q=2Z(qy)+L_q Zy+L_y Zq=3Zy.
$$
The left side is in $(\ker W_q)^\perp$ by the formula for $W_q^*$, whereas the right lies in $\ker W_q$ since $W_q^*W_q=L_q-L_q^2$. Thus $Zy=0$. Polarizing the preceding scalar identity at $q,z$ yields $(T_{qz}Z,Z)=0$ for all $z$. In particular take $z=y^2$, also in this endpoint. Applying the scalar identity at $y$ proves both remaining vanishing conditions. The reverse inclusion follows from the unit property.

For a family of nonzero outputs the simultaneous space is the intersection of their subalgebras. If nonzero it has its own unit $q$ by the same argument, and the proof above applied to each output gives the entire common endpoint. Also $T_e\ge0$ for a stress $e$ gives $(A,e)\ge(17/141)\|e\|^2$ with equality precisely when $e\in\mathcal C_Z$, by GlobalSeven (4). None of these statements forces an equality input.

**Unfinished VOA question.** With the hypotheses of PhysicalAction, $f=\omega-2q$ supports a highest vector of $f$-weight three. For $c_f=1-6/(m(m+1))<1$ the Kac formula would require $12m(m+1)+1$ to be square. Possible indices start with 5 and 20. For $m\ge20$ weights four and nine are excluded by the same square test. A possible next test is to project the triple product of this weight-three state at grade nine away from its own Virasoro descendants. Skew symmetry and the absence of a weight-four primary suggest that the needed singular products could be evaluated from the Virasoro Gram matrices. I have not checked nonvanishing or obtained any further exclusion.
