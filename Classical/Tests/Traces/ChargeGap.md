# An open interval above Ising charge

Classical argument for independent review, 13 December 2026. [Exact rational checks](gap.py).

Take the positive real primary table and mixed traces of [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) through four, plus the fifth trace with repeated inputs. Those are the only hypotheses. On the full table use $e^2=2e$ and $c=2(e,e)$.

**Claim.** No such element has $1/2<c\le 0.500001$. This includes saddles. Consequently if the full unit cubic has even one value at least $\sqrt{8/0.500001}$, it attains 4 and the three-input test succeeds.

The strategy is to extract an approximate sign, correct it within a prescribed distance, and use the resulting exact axis to exclude the proposed charge. No assumption about the symmetry group is made. The narrow interval matters for abstract tables. In the VOA setting the unitary Virasoro list gives a wider gap.

## 1. A band of nearly 96,256 directions

Suppose $1/2\le c\le 0.500001$. Put
$$
t=c/12,\quad a=2-2t,\quad x=e-c\omega/24,\quad n=\|x\|^2=c(24-c)/48,\quad u=x/\sqrt n.
$$
Let $h_i$ be the energies on the orthogonal complement of $e,\omega-e$, with orthonormal eigenvectors $v_i$. By [Norton's inequality](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative) all lie in $[0,2]$. Write $X_i=16h_i$ and
$$
R(X)=X(X-1)^2(X-8)^2,\qquad H(X)=X(8-X)^2(12-5X).
$$
The [power sums](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#3-one-nonnegative-polynomial) give
$$
\sum_i R(X_i)<44,\qquad
96255<\sum_i H(X_i)/343<96257 .
$$
In particular every $X_i<9$ because $R$ increases from $R(9)=576$ for $X\ge9$.

Mark precisely the indices in $I=[2/5,3]$ and write $P_0$ for the orthogonal projector onto their span, acting as zero on $x$ in the primary space. On $[0,9]$ we have
$$
|H(X)/343-1_I(X)|\le R(X).
$$
Outside the band use $|12-5X|\le33$ and $|1-X|\ge3/5$. Inside use $H-343=(X-1)^2(-343+82X-5X^2)$ and $X(8-X)^2\ge10$. Hence
$$
96211\le\operatorname{rank}P_0\le96301,\qquad
\sum_{X_i\in I}|X_i-1|\le\sqrt{96301\cdot44/10}<652.
$$
Since $F_u v_i=(h_i-t)v_i/\sqrt n$ and $n<1/4$, this also gives
$$
\operatorname{tr}(P_0 F_u)
\ge 2\left(96211(1/16-0.500001/12)-652/16\right)>3920. \tag{1}
$$

## 2. Odd products cost little

For the unscaled primary cubic $f_0$ let $w_{ijk}=f_0(v_i,v_j,v_k)^2$. Define
$$
Q(X,Y,Z)=\sum_{\mathrm{cyc}} X\left((X-1)^2(X-8)^2+
                 [17-X-(Y+Z-5)^2]^2\right).
$$
This polynomial is nonnegative. At the expected transverse triples $(0,0,0),(0,1,1),(0,8,8),(1,1,8)$ it vanishes. Its two useful properties are
$$
\begin{aligned}
Q(X,Y,Z)&\ge18 &&\text{on }[0,9]^3\text{ with an odd number of marked entries},\\
\sum_{ijk}w_{ijk} Q(X_i,X_j,X_k)&<1\,650\,000. \tag{2}
\end{aligned}
$$

For the first inequality use the four boxes $AAB,ABC,BCC,BBB$ with $A=[0,2/5], B=I,C=[3,9]$. This includes the boundaries on both sides. Take the ordinary interval lower bound of each nonnegative summand, using the exact minimum of a square on an interval, and bisect a longest side if the sum is less than 18. The function `test` succeeds after 1,149 terminal boxes.

For the second inequality write $r_i=h_i-t$, $V=F_x$, $Y_i=F_{v_i}$. For $p\ge q$ and $p+q\le3$ put
$$
C_{pq}(i)=\operatorname{tr}(V^p Y_i V^q Y_i)
-\frac{r_i^2}n(a^p r_i^q+a^q r_i^p).
$$
These are exactly $\sum_{jk}r_j^p r_k^q w_{ijk}$, since the subtracted row and column come from $u$. The primary traces for them are the six entries in [the existing evaluator](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/mixed_maximum.py), functions `rhs` and `fifth`, using $n,a$ here in place of its globals $n,b$. Both fifth traces have repeated inputs.

Collect each monomial of $Q$ with descending powers $i\ge j\ge k$, counting distinct permutations. The two smaller powers have $j+k\le3$. Thus the ordered sum of $nQ$ against $w$ is $\sum_l p_c(X_l)$, where for a monomial $X^iY^jZ^k$ the contribution to $p_c(X_l)$ is
$$
n X_l^i 16^{j+k}\sum_{d=0}^j\sum_{b=0}^k
\binom jd\binom kb t^{j+k-d-b}C_{\max(d,b),\min(d,b)}(l).
$$
The prefactor $n$ clears the denominator. This is polynomial of total degree at most seven in $X_l,c$. Eliminate the seventh and sixth powers using the monic $R$ to get
$$
p_c(X)=p_{\le5,c}(X)+(B_c X+D_c X^2)R(X).
$$
The exact bounds are
$$
B_c\le -8.7499,\qquad D_c=-3/64,\qquad
\sum_l p_{\le5,c}(X_l)<402600 .
$$
Since $n>61/250$, this proves (2). To reproduce all bounds in §§1–2, set $s=10^6(c-1/2)$. Every power sum of order $j\le5$ is polynomial in $c$ of degree at most $j$. The script interpolates each required polynomial of degree at most seven at $s=0,1,\ldots,7$, then bounds it on $[0,1]$ by the constant plus the sum of its positive or negative coefficients. All inequalities use rational arithmetic.

Let $S_0=I-2P_0$. A nonzero entry involving the line $u$ has even parity, since $u*u$ is parallel to $u$ and $F_u$ is diagonal. So the entire ordered odd sum is bounded above by $1\,650\,000/18$. Set $A_0=13858/3$, $f=f_0/\sqrt{A_0}$ and for each orthogonal involution $S$ on primary space write
$$
P=(I-S)/2,\qquad g=S^{\otimes3}f,\qquad M(S)=\tfrac12\|g-f\|^2.
$$
Then $M(S_0)<40$.

## 3. A nearby exact sign

**Correction lemma.** If $M(S_0)\le40$, there is a true sign with $\|P-P_0\|_F^2\le975$.

We give the necessary modifications to the [approximate-sign proof](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/ApproximateSign.md). The norm bound 4 on unscaled primary slices is available here. Indeed for the full product, maximize $m=\|v^2\|$ over unit $v$. Stationarity gives $v(v^2)=m^2v$ and Norton with $y=v^2/m$ gives $m^2=\|vy\|^2\le(v^2,y^2)\le4m$ by [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md). The Rayleigh quotient then bounds every unit slice.

Minimize
$$
\sqrt{M(S)}+d\|P-P_0\|_F^2,\qquad d=1/150
$$
over all orthogonal involutions, a compact space. At a minimizer $M\le40$ and $\|P-P_0\|_F^2\le (13/2)/d=975$. Suppose $M>0$.

View a tensor as a matrix of slices, with each slice a column. Write
$$
Y=(f-g)^t(f-g)/2,\quad Z=\operatorname{skew}(g^t f),\quad R_2=\operatorname{tr}Y^2 .
$$
Conjugation by $S$ transposes $g^t f$, so $Y$ commutes with $S$ and $Z$ anticommutes with it. We have three substitutes for the exact stationarity used in the earlier proof.

1. With $L$ skew and anticommuting with $S$, the path $\exp(tL)S$ stays an involution. Along it the derivative of $M$ has magnitude $3|\langle L,Z\rangle|$. The derivative of the penalty is bounded by $d\|P-P_0\|_F\|L\|_F$. Taking $L=Z$ therefore gives $\|Z\|_F\le w\sqrt M$, $w=1/7$, since $2d\cdot32/3<1/7$.
2. Flipping one common eigenline of $S,Y$ changes $\|P-P_0\|_F^2$ by at most 1. Hence the improvement of $M$ is at most $2d\sqrt M+d^2<1/10$. In that common eigenbasis, writing $Y=\operatorname{diag}(y_i)$, the same one-line flip estimate gives $0\le y_i\le l=1+32/A_0+1/60$.
3. The total squared projection of the difference slices onto the first slice space is $R_2+\|Z\|_F^2$ since $f^t(f-g)=Y+Z$. Thus in the tetrahedron upper bound replace $2BM+(\beta-B)R_2$ by $2BM+(\beta-B)(R_2+w^2M)$.

For clarity, here is the resulting scalar contradiction in the notation of [that proof](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/ApproximateSign.md#weight-the-contraction-by-the-error-in-each-direction). The sole change to the upper bound $U-V/m$ comes from item 3, with $m=R_2/M$. Use
$$
\begin{gathered}
B=155/(3A_0),\quad \beta=899/A_0,\quad U=1+3(\beta-B),\\
V=2(\beta-3B)-3(\beta-B)w^2 .
\end{gathered}
$$
The lower bound and the projection estimates there use only the diagonalization of $Y$, the bound $l$ and the slice norm. They apply without symmetry of $g^tf$. With $N=196883$, $M_0=40$, $p=0.084$, $t_0=4/5$, $c_0=9/5$, set
$$
\begin{aligned}
k&=3(2t_0-lt_0^2),& P_*&=4(3t_0-lt_0^2),& Q_*&=8t_0^2,\\
D&=p[P_*(\beta-B)+Q_*(\beta^2-B^2)],\\
E&=V-[P_*(1-B)+Q_*(1-B^2)]M_0/N-D/(2c_0),\\
W&=U+P_*B+Q_*B^2+c_0D/2.
\end{aligned}
$$
The same estimates yield $km+E/m\le W$ since $A_0^2 p^2>(644\cdot16/3+2050/9)M_0$. But $k,E>0$ and $4kE-W^2>0.07$. This proves the lemma.

## 4. The axes cannot be distinct

The ranks of two projectors differ by at most their squared Frobenius distance. Thus the exact sign of §3 has negative rank between $96211-975$ and $96301+975$, strictly between zero and 97,328. By [the rank gap](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md) its rank is 96,256 and it is the Ising sign of some $e_0$. Denote the unit primary direction of $e_0$ by $u_0$. Its negative space is the $1/\sqrt{564}$ eigenspace for $F_{u_0}$. The mean of its orthonormal squares has exactly this length by the same rank theorem, so the mean is $u_0/\sqrt{564}$. Using (1) and $\|F_u\|_F=\sqrt{A_0}<68$ gives
$$
\frac{96256}{\sqrt{564}}(u_0,u)=\operatorname{tr}(PF_u)>3920-32\cdot68,
$$
so $(u_0,u)>0.42$. The cosine $\rho$ between $e_0,e$ is greater than $2/5$ because their primary proportions in squared norm are $1-(1/2)/24,1-c/24$ and their stress components have the same sign.

Both idempotents have transverse energies at most $H_*=9/16$, including the zero on the complementary stress. Put $a_1=\|e\|^2$, $a_0=\|e_0\|^2$, $b=(e,e_0)$. Applying $L_e$ to the decomposition of $e_0$ along $e$ and its perpendicular, and then reversing the roles, gives
$$
2ba_i\le 2b^2+H_*(a_1a_0-b^2),\qquad i=0,1 .
$$
Add and use $a_1+a_0\ge2\sqrt{a_1a_0}$. Then $4\rho\le4\rho^2+2H_*(1-\rho^2)$. Unless $\rho=1$, this forces $\rho\le H_* /(2-H_*)=9/23<2/5$. So $e=e_0$ by the idempotent equation, proving the gap.

**First missing step.** We have no argument forcing any value at least $\sqrt{8/0.500001}$ or any first nearly optimal stress. At charge two even the residual bound in §1 fails. The [table-only lower bound](Seventh.md) remains much smaller.
