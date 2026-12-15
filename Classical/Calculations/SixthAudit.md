# Independent review of the two sixth-degree formulas and the maximum gap

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, December 15. I checked [GlobalSeven](GlobalSeven.md), [MaximumGap](MaximumGap.md) and the four companion scripts against the real positive invariant table and four mixed primary laws of [Recovery](../Reconstruction/Recovery.md). **Both sixth-degree identities and the strict bound $c<5.18$ pass.** The last section gives a small further improvement to **$c<5.178$** with the same test polynomials.

**One scope correction matters.** In the opening implication of GlobalSeven and in §4 require a **nonzero** stress. If a stress means only $e^2=2e$, as in [ThreeVectors](../Reconstruction/ThreeVectors.md), then zero qualifies and the inference to three pieces has no proof. The argument uses $c\ge 1/2$. Take $0<c<24$ wherever deleting *both* normalized lines. In MaximumGap positivity of $M$ follows already by testing the normalized unit, and the Hessian excludes $e=\omega$. I found no subsequent gap under these conventions. Neither argument supplies an axis or an unconditional three-piece split.

## 1. Projection and transport

Put $Z(x,y)=xy^t-yx^t$ for primary $x,y$. The skew operator $K+I/3$ in [Foundations](../Reconstruction/Foundations.md) equals $282\Pi$. Therefore $C(x,y)=[L_x,L_y]=282\Pi Z(x,y)$. The Hilbert–Schmidt normalization gives
$$
\langle Z(x,y),Z\rangle=-2(y,Zx),\qquad
W_x y=\sqrt{282}\Pi(x\wedge y),\qquad W_x^* Z=-\sqrt{564}\,Zx.
$$
This gives $W_x^*W_x=L_{x^2}-L_x^2$ on the full table, including the scalar direction. The output rank follows by taking the skew trace of $\Pi$. With $m=196883$ it is
$$
\frac{\binom m2-\tfrac12 m\cdot13858}{846}=21296876.
$$
Here each scaled cubic slice $D_i=\sqrt3 F_i$ contributes $\tfrac12((\operatorname{tr}D_i)^2-\operatorname{tr} D_i^2)$ to the skew trace of its tensor square.

I checked the transport sign against the subtraction in [FlowAudit §1](FlowAudit.md). Transposing the skew anticommutator gives $-2\operatorname{tr}(L_x^2L_y[L_a,L_b])$ in the pairing. The repeated fifth subtraction contributes $104$ times the sum of the two required commutator forms. Dividing by $564$ gives $26/141$. Replacing $x$ by $x+tj$ adds $2tW_xy$ from the square and $tW_xy$ from the product, so the scalar extension is indeed $3tI$.

## 2. Rebuilding the Gaussian Gram

The Gaussian method needs the squared norm of each residual as an operator on the *whole* commutator image. All six letters are self-adjoint there. The inner product $\mathbb E\operatorname{tr}(B C)$ has no missing transpose. A zero squared norm forces a polynomial identity, since the Gaussian has full support in finite dimension.

I ran [global_sixth.py](global_sixth.py) and independently reconstructed all 21 entries, without its ladder builder. In the second calculation each projector separately had the four terms
$$
\frac{(1-\mathrm{flip})(1+\sum_i D_i\otimes D_i)}{1692}.
$$
I propagated a pair of wire ends through these choices. The letter $T$ places $D_x$ on either wire, $U$ places a cubic vertex whose third leg meets a second cubic with two $x$ inputs, $D$ places two successive $D_x$ on one wire, and $E$ places one on each. For $M$ I broke one wire and attached an $x$ to each cut end. This last rule follows directly by multiplying $W_xW_x^*$ out, giving $282\Pi\{xx^t,Z\}$ on the image. The external factors for $T,U,D,E,M$ are respectively $141/(26\sqrt3),47/26,1/3,1/3,282$. Each $I_x$ supplies a free metric pair.

Closing the wires and taking the three pairings gave 20,304 terms before cancellations. I used the separate pentagon routine in [independent_hexagon.py](../AxisMoments/independent_hexagon.py), which compares permutations admitting immediate shorter cycles. The only nontrivial girth-five values encountered in this calculation, with the scaled cubic, were
$$
-234466176696262062240,\qquad
-2500947039440482320458238,\qquad
1111245735112199147961240.
$$
The first has ten vertices and the last two have twelve. This check shares the metric contraction and short rules with the original script. I checked those rules against the stated primary laws. After scaling, the triangle coefficient is $2697$, the square tree coefficients are $496,-348,496$, and the adjacent and crossing metric coefficients are $965,120$. The five cyclic coefficients are $89,12,-66,185,30$. The [fifth derivation](../AxisMoments/fifth_from_ranks.py) reran with squared error zero and no degree-five replacements. The fifth remainder is alternating, so the summed swap rule remains valid when its external legs contract against the rest of a graph. No fourteen-vertex calibration enters this check.

Every entry agreed with the displayed triangle. In the order $I_x,U,T_x^2,M,D,E$, both
$$
(25,17,5,121/3,-564,0),\qquad (1,5,-7,29,0,564)
$$
are exact null vectors. This proof needs only the integrated entries. It does not infer separate quartic coefficients from a single Gaussian evaluation.

## 3. Restoring the scalar line and removing the two stress lines

For the double commutator the primary block acquires $\{xx^t,Z\}/3$. Hence after projection and multiplication by $564$ the correction is $2M/3$. The resulting $M$ coefficient is $121/3+58+2/3=99$. The scalar part of $x^2$ contributes $\|x\|^2 I$ to $T_{x^2}$. Under $x\mapsto x+tj$ the changes to $27T_{x^2}$ and $9T_x^2$ cancel. For $L_eZL_e$ the $Z$ in the middle kills the scalar direction, so the primary block simply compresses $(X+tI)Z(X+tI)$. Substitution gives $(72t-10)S$ and $(24t+288t^2)I$ as stated.

The form of the compressed double commutator is $\|[L_e,Z]\|_{\rm HS}^2$. The transport identifies the interior image with the energies $2+h$ there, because $W_e^*W_e=L_e(2I-L_e)$. The orthogonal complement is invariant by self-adjointness and has $M=0$. This proves the full interval $[0,6]$ and the asserted extreme-eigenvalue kernel equality.

For $Z=[L_e,L_y]$ at interior energy $h$ the two eigenvalue evaluations reduce to
$$
9(2+h)(4-h)+99r=72+108r,
$$
$$
7(2+h)^2+(72t-10)(2+h)+24t+288t^2-29r
=8-40h+36h^2+168t+72th+288t^2.
$$
Here $r=h(2-h)$ and the outer factor $r$ in each sum comes from $\|Z\|^2/564$. At $h=0,2$ commutation kills both full sums.

For a transverse unit $y$, the columns of $L_y$ through normalized $e,f$ are $hy/\sqrt{6t}$ and $(2-h)y/\sqrt{6(2-t)}$. These columns have no component on either stress line. Thus any symmetric ordered-pair test $\phi$ loses exactly
$$
\frac{4h^2}{c}\phi(2,h)+\frac{4(2-h)^2}{24-c}\phi(0,h).
$$
In particular the second mixed sixth sum loses $2h^3(2-h)^2/(3t)$. This accounts only for those two lines. With an extra transverse vector at zero the $f$ column need not vanish, but it pairs equal energies and both new tests vanish there. As a check at $c=h=1/2$, the full second test is $9/2$ and the transverse value is zero.

## 4. MaximumGap

The comparison at $a=h/(2-h)$ follows by expanding the cubic on $a q\pm\sqrt{1-a^2}\,v$. The term with two $q$'s vanishes, and the term with one $q$ is $3Ma(1-a^2)h/2$. At $h=1$ the quotient tends to zero. For perpendicular $w,v$, writing $d=d_i$, $b=(Dv,v)$, the final Cauchy step is
$$
8\sqrt{d(d+3b)}\le 10d+6b.
$$
The difference of squares is $36(d-b)^2$. The off-diagonal row norm follows by maximizing the linear functional $v\mapsto(v,w^2)$ on the perpendicular unit sphere. The compression by $P^{1/2}$ preserves that perpendicular space since $w$ is a coordinate eigenvector. The diagonalization and weighted sum are valid for zero weights as well. Symmetry in all three positions is essential in the error term. For fixed $j$, the sum in $i,k$ with just $p_i$ is bounded by the marginal test at $j$.

I checked [maximum_gap.py](maximum_gap.py) and formed all eight rows a second way. Starting with full multiplication on a primary pair, the fourth moments before the shift are $166av+50v^2+322u/3$ and $332v^2-116av+40u/3$ for $a=2-2t$, $v=h-t$, $u=3t(2-t)$. In the fifth formula on primary trees the five full-trace coefficients become $30,4,-22,62/3,10/3$ by scalar visits. I applied the binomial shift by $t$ to these full traces and removed the two columns above. All eight resulting polynomials after multiplying by $c(24-c)$ agree identically with the script's centered route.

For the mass and slack I used the first five primary powers and [Seventh, equation (2)](../Tests/Traces/Seventh.md) directly. In the enlarged test $g$ the top two coefficients after shifting are $1,-7a/4$, so the unknown sixth moment cancels. Remove the centered primary line by evaluating at $a+t$. This gives the same two polynomials as the imported recurrence. The [seventh calculation](../Tests/Traces/seventhTable.py) also reran with residual zero. The enlarged factor exceeds $2.27$ throughout the charge interval.

For an independent interval test I used direct monomial coefficients, then the tensor product of the maps $x^j\mapsto(\binom ij/\binom nj)_{i=0}^n$. The following are the Bernstein minima on the rescaled unit square or interval, in the actual degrees after cancellation.

| Nonnegative polynomial | Degrees | Smallest coefficient |
|---|---|---:|
| $c(24-c)$ times score slack | $(5,6)$ | $823535705283/9765625000$ |
| $c(24-c)$ times marginal slack | $(5,5)$ | $85590646/105625$ |
| $N-12680$ | $5$ | $15694951717/3872000000$ |
| $1.67$ minus enlarged slack sum | $7$ | $326551809727/120000000000000$ |

The pairwise polynomial of bidegree $(7,7)$ passed a different subdivision, bisecting both coordinates at once. It used 136 squares through depth six, with strictly positive final minimum. The nonnegative weight, its upper bound one and its cubic majorant all check. The original script's 94 rectangles also pass. The lower and upper bounds on $T/N$ using the draft's rounded constants are respectively greater than $62.354$ and less than $57.738$. The contradiction uses global maximality. The earlier local bound supplies the range above $5.2$.

## 5. Other consequences in GlobalSeven

[global_seven.py](global_seven.py) and [global_three.py](global_three.py) passed. The open calculation after eliminating $T_x^2$ only needs the short trace laws through four. The residual moments remove the centered line at shifted energy $4-t$ and add back exactly $k$ copies at shifted energy two when $0<c<1$. Monotonicity here is positive semidefinite order on the Hankel matrix, which is enough even if one makes no assumption about a determinant away from that cone. At $c=7/10$ the determinant threshold in $k$ is exactly $6701164869672371978/4271128540588369$, strictly between $1568$ and $1569$. Thus at least $1570$ dimensions remain including the complementary stress. The two strict positivity tests at $c=1,k=0$ concern the moment conditions only.

For three strictly interior levels the endpoint row rule follows by commuting with $L_e$ or $L_f$. The fourth-moment equations use $q=2(M_{31}-M_{22})$ and $w=2M_{40}-8M_{31}+6M_{22}$. The factor $2P(2)$ in $J$ is the endpoint energy times $P(2)$, with the first slot fixed. There is no additional factor two from symmetry in that step. The two remainder checks pass. The four block traces for unit $v\in A'$ can be recovered because the zero block vanishes, leaving exactly four distinct nodes. Each of the two matrix entries through the normalized stress contributes $4/(6t)$ to the squared norm. At $k=2$ the trace-free two-dimensional slice has eigenvalues $p,-p$ at the cubic maximum. The two-piece upper bound follows since $s(c-s)$ increases on $[1/2,c/2]$ and $(c-2s)^2$ decreases there. The factored difference has the stated sign, and $F(6/5)=18718/8543<3$ handles $k\ge3$. Equality at $6/5$ forces a charge-half piece. The nine checks in [three_int2.py](three_int2.py) give zero. They test just the stated symmetry equations.

## 6. Optional sharper weighted bound and charge certificate

One can keep the row and column through $w$ in the diagonalized matrix. Take any unit $v$ in the transverse space, $z=(w,v)$, $d=d_i$, $b=(Dv,v)$. The cubic comparison on $w\pm\sqrt3 v$ now gives
$$
|(w,v^2)|\le\frac M6\left[\sqrt d+
\sum_{\pm}(2\pm\sqrt3 z)\sqrt{d+3b\pm2\sqrt3 dz}\right].
$$
The two coefficients are positive and sum to four. Weighted Cauchy bounds the sum by $4\sqrt{d+3b+3dz^2}$. Apply the preceding squared inequality with $b+dz^2$ in place of $b$. This gives
$$
|(w,v^2)|^2\le M^2\left(\tfrac34 d+\tfrac32 b+\tfrac32 dz^2\right).
$$
For each unit eigenvector $v$ of the entire compressed weighted matrix substitute $P^{1/2}v$ by homogeneity. Its norm is at most one. The sums of the three terms are bounded by $3dN/4$, $3H/2$, and $3dp_i/2$ respectively, before multiplication by $M^2$. Multiply by $p_i$, sum, and use $p_i^2\le p_i$ to obtain
$$
\boxed{T\le M^2\big(9NH/4+3H/2\big).}
$$

Use the same polynomials, coefficient vector and pointwise majorants on $[2589/500,26/5]$. The enlarged factor still exceeds $2.27$. The four Bernstein tests above, in the same order and degrees, now give the following certificate.

| Bound | Smallest coefficient |
|---|---:|
| Score $\ge108.5-500d_i$ | $245593687087093983/15625000000000000$ |
| Marginal $\le942$ | $2983446/105625$ |
| $N\ge12663$ | $33795271009417/35200000000000$ |
| Enlarged slack sum $\le1.832$ | $5583515318277300581/10800000000000000000000$ |

Thus $H\le257625/15367$. Substitution gives
$$
\frac TN\ge108.5-\frac{500H+360\cdot942\cdot1.832}{12663}>58.776,
\qquad
\frac TN\le\frac{8}{5.178}\left(\frac94+\frac{3}{2\cdot12663}\right)H<58.282.
$$
This excludes the closed interval and proves $c<5.178$ for the global maximum. The independent coefficient calculations used exact rationals. The separate check below reproduces the improved inequalities with the existing script's interpolation method, without editing it. Run in the directory containing this note.

~~~python
import maximum_gap as m
Q = m.Q
lo, hi = Q(2589, 500), Q(26, 5)
def charge(u):
    return lo + (hi-lo)*u
def score(u,h):
    c = charge(u)
    return c*(24-c)*(m.pair(m.B,m.row(c,h))-Q(217,2)+500*(1-h))
def marginal(u,h):
    c = charge(u)
    v = m.row(c,h)
    return c*(24-c)*(942-Q(3,1000)*v[0]-(400*v[4]-280*v[2]+49*v[1])/338)
F = m.m.mul([0,1],[-m.r,1],[-m.r,1],[-m.s,1],[-m.s,1])
E = Q(229,125)
m.grid("score", score, 5,6)
m.grid("marginal", marginal, 5,5)
m.grid("mass", lambda u,_: m.pair(m.m.moments(charge(u)),F)/m.A-12663, 5)
m.grid("slack", lambda u,_: E-m.m.bound(charge(u)), 7)
H = E/(m.A*Q(127,100))
assert H == Q(257625,15367)
assert Q(217,2)-(500*H+360*942*E)/12663 > Q(58776,1000)
assert 8/lo*(Q(9,4)+Q(3,2*12663))*H < Q(58282,1000)
~~~
