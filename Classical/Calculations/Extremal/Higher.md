# The first two changes in the action of the weight-twelve Casimir

*AI-generated research note for review, 15 December 2026. [Exact checks](higher.py)*

Let $V$ be a real VOA of CFT type with normalized positive invariant form, $c=24$, $V_1=0$. Let $P_h$ denote the Virasoro primaries, $\pi_h$ their orthogonal projector, $P=P_2$ and $d=\dim P=196883$. Use $Y(a,z)=\sum a_i z^{-i-1}$, $o(a)=a_{\mathrm{wt}(a)-1}$. With an orthonormal basis $p_i$ of $P$ and the full ordered tensor norm set

$$
 C_n(H)=\sum H_{ij}(p_i)_{3-n}p_j,\quad B_n=\pi_n C_n,\quad
 \lambda_n=C_n(I),\quad w_n=B_n(I),\quad w=w_{12}.
$$

**Result.** Every $o(w_n)$ preserves $P_h$ for $2\le h\le6$. All are scalar through $h=5$. On $P_6$ they lie in the span of the identity and the projection onto $\operatorname{im}B_6$. For $w$ itself the full restrictions are

| $h$ | Eigenvalue | Multiplicity |
|---|---:|---:|
| 2 | $20620704/878199601$ | 196883 |
| 3 | $-11056656/878199601$ | 21296876 |
| 4 | $5173344/878199601$ | 842609326 |
| 5 | $-2179920/878199601$ | 19360062527 |
| 6 | $-3523416/14884739$ | 293553734298 |
| 6 | $56015540/14884739$ | 18538750076 |

At weight seven even preservation fails. More precisely,

$$
 L_2 o(w)|_{P_7}=22 B_5B_7^*\colon P_7\twoheadrightarrow P_5 .
$$

Thus the first splitting is a pre-existing pair subspace, while the next grade detects a transition to descendants. These statements use no assumption about a group action.

## 1. Inputs at equality

We list the prior inputs precisely. The [capacity identities, §§1–4](../../Papers/Capacity.md) use the mode commutator and orthogonal Virasoro projection. On symmetric and skew matrices respectively they give

$$
 I=J/d + m^*m/A+B_4^*B_4/54+B_6^*B_6/4,\qquad
 I=B_3^*B_3/564+B_5^*B_5/4 ,
$$

where $JH=(\operatorname{tr}H)I$, $m=B_2$, $A=13858/3$, $mm^*=AI$, $mI=0$. Also $\lambda_2=d\omega/6$. The same calculation gives $B_3^*B_3/564$ and $B_4^*B_4/54$ orthogonal projections of ranks $21296876$ and $842609326$. As the summands of the symmetric identity other than the last are projections dominated in sum by $I$, their images are orthogonal. Hence $B_6^*B_6/4$ is the complementary projection of rank $d(d+1)/2-1-d-842609326=18538750076$.

By [the equality calculation, §§2–4](Equality.md), the $\lambda_n$ lie in the Virasoro vacuum family through $n=11$, and $w=\lambda_{12}-\pi_{\rm vac}\lambda_{12}$. The character is $j-744$ and $P$ generates $V$. The last two conclusions use [Tuite and Van, Props. 4.2 and 4.4, §6](https://arxiv.org/pdf/1401.5229#page=11) at lowest primary weight two. No rationality hypothesis is used here. Removing Virasoro descendants through grade six gives the displayed total dimensions. In particular $B_5$ maps onto $P_5$, since its rank is $d(d-1)/2-21296876$.

For reproducibility, the projection used here is elementary. Let $G$ be the level $n-h$ Virasoro Gram matrix on a norm-one highest vector of weight $h$, indexed by decreasing partitions $u$ (omit ones at $h=0$). Put

$$
 b_u=\prod_i (n-\sum_{j<i}u_j+u_i-2),\qquad v_{nh}=b^tG^{-1}b .
$$

Indeed $L_k C_n=(n+k-2)C_{n-k}$ for $k>0$. The level contribution to $\|C_n(H)\|^2$ is $v_{nh}\|B_h(H)\|^2$. For $\lambda_n$ the vacuum coefficients are $dG^{-1}b$, and the full squared norm divided by $d$ is $d/3+(n-3)13859/3+\binom{n-1}3+\delta_{n4}$ for $n\ge4$. The script checks the vacuum cancellations at $4,6,8,10$, the nonzero remainder at 12 and all descendant counts used here.

## 2. Four polynomial moments

Write $a[s]=a_{\mathrm{wt}(a)-1+s}$ for the mode lowering by $s$. For $s\ge0$ set

$$
 Q_t^{(s)}=\sum_i p_i[s-t]p_i[t]\big|_{P_h},\qquad
 f_r^{(s)}(t)=\binom{2r+1+t}{2r}+\binom{2r+1+s-t}{2r}.
$$

Use polynomial binomial coefficients. For $s=0$ abbreviate $Q_t^{(0)}=Q_t$. After primary compression $\pi_h Q_t$ is positive semidefinite by adjunction. For $h\ge3$ we claim

$$
 \lambda_{4+2r}[s]\big|_{P_h}
 =\delta_{s0}\frac{dh}{6}I+
 \sum_{t=\lceil s/2\rceil}^{h-2}
 \frac{f_r^{(s)}(t)}{1+\delta_{2t,s}} Q_t^{(s)}. \tag{1}
$$

At $h=2$ include also the possible vacuum intermediate $t=2$ whenever $2\ge\lceil s/2\rceil$.

To check the order of factors, use the normal product of $\partial^{2r}Y(p_i,z)/(2r)!$ with $Y(p_i,z)$. The derivative on $p_i[t]$ gives the first binomial. For $t\ge-1$ this mode is on the right. For $t\le-2$ it is on the left, giving $Q_{s-t}^{(s)}$. A rightmost lowering $t>h-2$ vanishes by grading, $V_1=0$ and orthogonality to $p_i[-h]\mathbf1$ for $h>2$. This last state is a derivative of $p_i$.

To combine the terms at $t$ and $s-t$ one may exchange the modes when $s>0$. Indeed the summed commutator is

$$
 \sum_i[p_i[s-t],p_i[t]]=(s-2t)d L_s/12\qquad(s>0),
$$

by $(p_i)_0p_i=L_{-1}((p_i)_1p_i)/2$ and $\lambda_2=d\omega/6$. This kills the input. At $s=0$ the sole reversed pair requiring a commutation is $t=-1$, of coefficient one. Its correction is $\sum_i[(p_i)_2,(p_i)_0]=dL_0/6$. This proves (1), with the central node counted only once.

The polynomials $f_r^{(s)}$ have degree $r$ in $(t-s/2)^2$ and leading coefficient $2/(2r)!$. The nodes in (1) are distinct in this variable. For $r=0,1,2,3$ the left sides are modes of vacuum descendants. They vanish on $P_h$ for $s>0$ and are scalar there for $s=0$, by commuting Virasoro modes into order. Consequently

* for $h\le5$, every $Q_t$ in (1) acts scalarly on $P_h$,
* for $h\le6$ and $s>0$, every $Q_t^{(s)}$ occurring there vanishes,
* for $h=6$ and $s=0$, all the displayed $Q_t$ lie in the span of $I,Q_4$.

Indeed the first two cases have at most four nodes. In the last, move the fifth node to the other side before inverting. This is an identity of maps to the full target grade.

For clarity these conclusions pass from $\lambda_n$ to $w_n$. Odd $w_n$ vanish by skew symmetry modulo translations. By the Ward formula in §1 the difference $\lambda_n-w_n$ is a linear combination of descendants of $w_k$ with $k<n$, including the vacuum. Even if a Gram matrix is singular one can select a basis of descendant words. On a highest input, if $a[s]$ kills it for every $s>0$, then the same holds for each descendant of $a$, and

$$
 (L_{-k}a)[0]=(-1)^k\big((k-1)h+\mathrm{wt}(a)\big)a[0] \tag{2}
$$

on this input. For $k=1$ use translation. For $k\ge2$ normal order the $(k-2)$nd divided derivative of the stress tensor with $Y(a,z)$. Terms with $L_j$ on the left, $j\le-2$, vanish, and on the right only $L_0,L_{-1}$ contribute, using $[a[s+1],L_{-1}]=(\mathrm{wt}(a)+s)a[s]$. This proves (2) and the positive-mode assertion. Induction now gives the same conclusions for every $w_n$. In particular $[L_s,o(w_n)]=(n-1)s w_n[s]$ for $s>0$ proves preservation of primaries through grade six.

## 3. A formula at every grade

Take the linear combination $\lambda_{12}+1000\lambda_4-493\lambda_6+115\lambda_8-15\lambda_{10}$ of zero modes. Its polynomial in (1) is

$$
 \frac{2}{8!}t^2(t^2-1)(t^2-4)(t^2-9)
 =\frac t4\binom{t+3}7 .
$$

With $a=(-1000,493,-115,15,-1)$ and $u_n(h)$ the scalar of $o(\pi_{\rm vac}\lambda_n)$ from (2) and §1, this gives the **uncompressed** formula for every $h\ge2$

$$
 o(w)|_{P_h}=c(h)I+\sum_{t=4}^{h-2}\frac t4\binom{t+3}7 Q_t,\qquad
 c(h)=\sum_{r=0}^4 a_r\left(u_{4+2r}(h)-dh/6\right). \tag{3}
$$

Every coefficient is positive in the sum. After compression $c(h)$ is a lower bound, with equality on precisely the common kernel of all $p_i[t]$ for $4\le t\le h-2$. At $h=6$, $Q_4=C_6 B_6^*$ by adjunction, as the intermediate $\omega$ pairs to zero by primarity and skew symmetry. On $\operatorname{im}B_6^*$ all lower pair projections vanish by §1 and parity. Thus $Q_4=B_6B_6^*$, four times the indicated projection, giving the exact gap.

## 4. Why preservation stops at six

At $(h,s)=(7,2)$ the nodes in (1) are $t=1,\ldots,5$. Subtract the unique combination of the four vacuum polynomials interpolating the $r=4$ polynomial at the first four nodes. The remainder is the same factored polynomial as in §3 evaluated at $t-1$, hence has value one at the fifth. The positive modes of vacuum terms vanish. Thus $w[2]=Q_5^{(2)}=C_5 B_7^*$ on $P_7$. Again the possible intermediate $\omega$ is orthogonal by primarity.

On skew matrices put $R=B_3^*B_3/2$, with eigenvalues $0,282$. The pair Gram formula in [Capacity, §2](../../Papers/Capacity.md) holds at every $n\ge 3$ by exactly its commutator calculation. At seven it gives $C_7^*C_7=6R+20I$. The Gram coefficients $v_{73}=428/141$, $v_{75}=1349/307$ give

$$
 B_7^* B_7=6R+20I-\frac{428}{141}(2R)-\frac{1349}{307}B_5^* B_5
 =\frac{744}{307}\Pi_{\ker B_3}
$$

on this skew space, where $B_5^* B_5=4\Pi_{\ker B_3}$. Both maps kill symmetric tensors. Thus $C_5=B_5$ on $\operatorname{im}B_7^*$, and $B_5B_7^*(B_5B_7^*)^*=(2976/307)I_{P_5}$. The asserted lowering identity follows from the primary commutator at $s=2$.

In fact the entire descendant component is

$$
 (I-\pi_7)o(w)|_{P_7}
 =\frac{77L_{-2}+143L_{-1}^2}{307}\, B_5 B_7^* .
$$

For $s=1$ the interpolated polynomial has roots $1,2,3,4$ and their images under $t\mapsto1-t$, with leading coefficient $2/8!$. Its value at $5$ is $2$. Therefore $w[1]=2C_6B_7^*=L_{-1}B_5B_7^*$ on $P_7$. The last equality follows by skew symmetry on $\operatorname{im}B_7^*$, where $C_j=0$ for $j<5$. Applying $L_1$ and $L_2$ to the proposed descendant gives precisely $11L_{-1}B_5B_7^*$ and $22B_5B_7^*$, since $3\cdot77+22\cdot143=11\cdot307$ and $32\cdot77+30\cdot143=22\cdot307$. Subtracting it leaves a vector killed by $L_1,L_2$, hence by all positive Virasoro modes.

## 5. Consequence for symmetry

Any VOA automorphism acting scalarly on $P$ must be the identity. Indeed the nonzero product $m$ forces that scalar to equal its square and $P$ generates. Consequently no nonidentity automorphism arises as a polynomial in these zero modes, or by choosing signs on their eigenspaces while remaining scalar on $P$. Even without generation a nonscalar sign on $\operatorname{im}B_6$ cannot arise from an automorphism fixing $P$ pointwise, because $B_6$ is made from $P$.

The result leaves open methods using other states or nonzero modes, and does not decide whether equality forces the Monster. It supplies no competing VOA. Run `python3 -B higher.py` from this directory to check the rational arithmetic using only the standard library.

[The four-mode proof](../../Papers/FourModes.md) · [Licenses and reuse](../../../LICENSING.md)
