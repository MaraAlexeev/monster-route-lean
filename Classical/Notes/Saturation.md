# Equality for the second iterate

[Overview](../AllSizes.md) · [The sharp bound](SharpSign.md) · [One-ended diagrams](OneEnd.md)

**13 December 2026 · Proposed classical argument for human review**

Use the [primary mixed traces](Local-algebra-next.md#the-equations-on-the-traceless-space) on a positive real space $P$. Write $A=13858/3$, $F_x y=x*y$, $Jx=F_x/\sqrt A$ under the real isometry $P\otimes P=\operatorname{End}(P)$, and

$$
Q(X)=J^*(X\otimes X)J.
$$

The second mixed trace makes $J$ isometric. For every contraction $X$ we have $\|Q(X)\|_{\mathrm{op}}\le 1$. Here powers of $Q$ denote composition.

**Claim.** With the first four mixed traces, $\|Q^3(X)\|_{\mathrm{op}}=1$ is equivalent to $X$ being an orthogonal cubic symmetry up to overall sign. With the nonalternating fifth mixed trace as well, the same equivalence holds for $Q^2$. One iteration does not suffice even in the known example.

The essential extra ingredient for two iterations is a uniqueness test comparing two tables. Neither this test nor the equality criterion supplies a new symmetry by itself.

## 1. Two levels of equality

For any $0\ne v\in P$, write $S_v=\operatorname{im}F_v$. Then

$$
\sum_{a\in S_v}\operatorname{im} F_a=P.
$$

Indeed a vector $z$ orthogonal to that sum has $F_z F_v=0$. By transposition $[F_z,F_v]=0$. The fourth trace implies $[F_z,F_v]=K(zv^t-vz^t)$, with $K(M)=\sum_i F_i M F_i$ invertible on skew matrices by the [two skew eigenvalues](PowerDescent.md#1-how-to-distinguish-one-copy). Thus $z$ is proportional to $v$. The real self-adjoint $F_v$ is nonzero by the second trace, so $F_v^2\ne 0$ and $z=0$.

For a contraction $Y$, equality $\|Q(Y)u\|=\|u\|$ forces

$$
Y F_u Y^t=F_{Q(Y)u},\qquad S_u\subseteq\ker(I-Y^tY).
$$

The first assertion is equality in the projection $JJ^*$. For the second, first apply $Y$ on one leg of $Ju$, then on the other. Neither application can lose norm. Hence every column of $F_u$ is in the top singular space.

Set $B=Q(X)$ and choose a unit $v$ with $w=Q(B)v$ unit. Then $B F_v B^t=F_w$ and $B$ preserves length on $S_v$. Applying the preceding equality again gives $XF_aX^t=F_{Ba}$ for $a\in S_v$ and forces $X$ to preserve length on $\sum_{a\in S_v} S_a=P$. Thus $X$ is orthogonal.

This already proves the three-iteration assertion. Applying the argument to $Q(X)$ gives $B$ orthogonal, and the same conclusions hold for $X$ because $\|Q^2(X)\|_{\mathrm{op}}=1$. The identity $XF_aX^t=F_{Ba}$ now holds for all $a$. The third mixed trace shows that $B$ preserves the cubic. Therefore $B^tX$ commutes with every slice. Its image under $K$ is $A B^tX$, so [the spectral gap](PowerDescent.md#1-how-to-distinguish-one-copy) shows it is scalar. Orthogonality gives $X=\pm B$. Conversely a cubic symmetry $C$ satisfies $Q(\pm C)=C$.

## 2. For two iterations the sign is common

The previous equalities imply

$$
X^{\otimes4}(J\otimes J)Jv=(J\otimes J)Jw.
$$

Indeed $Jv\in S_v\otimes S_v$, so $(X\otimes X)J=JB$ on each relevant input. Define

$$
K_v(M)=\sum_{i,j} (F_v)_{ij} F_i M F_j .
$$

Cross-contract the displayed four-tensors to obtain $XK_v(M)X^t=K_w(XMX^t)$. In indices, the tensor before crossing has entries $A^{-3/2}\sum_{ij}(F_v)_{ij}(F_i)_{rs}(F_j)_{tu}$, and the contraction uses $M_{st}$. We have $K_v(I)=899 F_v$ by the third trace. Thus $XF_vX^t=F_w$, giving $Bv=w$ as well.

For every $a\in S_v+\mathbb Rv$, the fourth trace gives

$$
K_v(F_a)=\tfrac{496}{3}(F_vF_a+F_aF_v)-116F_{v*a}
 +\tfrac{965}{9}(va^t+av^t)+\tfrac{40}{3}(v,a)I.
$$

Indeed its $(r,u)$ entry is $\operatorname{tr}(F_{e_r}F_aF_{e_u}F_v)$. We know $XF_aX^t=F_{Ba}$ and $XF_{v*a}X^t=F_{B(v*a)}$ because $v*a\in S_v$. Also $(Bv,Ba)=(v,a)$ since $B$ is a contraction preserving $\|v\|$. Comparing both sides of crossed equivariance, the anticommutator and scalar terms cancel. The remaining slice $F_{B(v*a)-w*Ba}$ is proportional to a difference of two symmetric outer-product sums, hence of rank at most four.

Every nonzero slice has rank greater than four. For a unit vector $t$ we have

$$
\|t*t\|^2=\langle tt^t,K(tt^t)\rangle\le 899+(A-899)/196883<900.
$$

This follows by splitting off the scalar projection. By symmetry $\|F_y\|_{\mathrm{op}}^2\le 900\|y\|^2$, while $\|F_y\|_F^2=A\|y\|^2$ with $A>4500$. Consequently the slice vanishes, and

$$
(Xv)(Xa)^t+(Xa)(Xv)^t=w(Ba)^t+(Ba)w^t .
$$

Taking $a=v$ gives $Xv=\varepsilon w$ for one sign $\varepsilon$. The linear map $t\mapsto wt^t+tw^t$ is injective since $w\ne 0$. We conclude $Xa=\varepsilon Ba$ for every $a\in S_v+\mathbb Rv$ with this **same** sign.

Put $C=\varepsilon X$. The transported cubic $g(x,y,z)=f(Cx,Cy,Cz)$ satisfies $G_a=C^tF_{Ca}C=F_a$ on $S_v$. It remains to show that $g=f$.

## 3. A uniqueness test for slices

Suppose $f,g$ satisfy the first five trace formulas on the same positive real space. Only the nonalternating part of the fifth is needed. Let $h=g-f$, let $H_x=G_x-F_x$, and set

$$
W=\operatorname{span}\{H_x z:x,z\in P\}.
$$

Then $h$ is supported on $W^{\otimes3}$ by symmetry. For a contradiction assume $W\ne0$. Define

$$
U=\{y:F_y|_W=\beta(y) I_W\}
$$

with equality as maps into $P$, including absence of any component outside $W$. This is a linear subspace with a linear functional $\beta$. The difference $H_y$ is supported on $W\times W$ and has zero trace. For $y\in U$, $\langle F_y,H_y\rangle=\beta(y)\operatorname{tr}H_y=0$. Since $\|G_y\|_F=\|F_y\|_F$, this forces $H_y=0$ and $y\perp W$.

We prove that if $U\ne0$, the absolute cubic on its unit sphere is at least $\sqrt{5420/147}$. Agreement of $F_a$ and $G_a$ on all $a\in S_v$ gives $W\subseteq\ker F_v$, hence $0\ne v\in U$.

Fix $y\in U$ and abbreviate $\beta=\beta(y)$, $D=F_y-\beta I=G_y-\beta I$. We have $DH_z=H_zD=0$ for all $z$. Also $y*y\perp W$ since $(y*y,w)=(y,F_yw)=0$ for $w\in W$. Thus $L=F_{y*y}=G_{y*y}$ is common to both cubics. For arbitrary $z,t,a$ the difference of

$$
\operatorname{tr}(D F_z D F_t F_a)
$$

between the two tables is zero because each of the variable slices neighbors $D$.

Write $h_0=h(z,t,a)$, $h_z=h(Lz,t,a)$, $h_t=h(z,Lt,a)$, $h_a=h(z,t,La)$. The two fourth traces from expansion each have difference $(644/3)\beta h_0$. Indeed a pair containing $y$ is common, and its projection on $W$ is $\beta$ times the projection of its other argument. All metric terms are the same. The triple trace has difference $899h_0$.

For the fifth trace, label the cyclic order by $(y,z,y,t,a)$. The alternating term vanishes since $y$ repeats. In the table below the entries are the differences before multiplying by the coefficient of the indicated column. Write $b=\beta^2h_0$ and $q=\|y\|^2 h_0$.

| Cyclic order | $[12\vert3\vert45]$ | $[14\vert3\vert25]$ | $[15\vert3\vert24]$ | $g_{12}f_{345}$ | $g_{13}f_{245}$ |
|---|---|---|---|---|---|
| $yzyta$ | $b$ | $b$ | $b$ | $0$ | $q$ |
| $zytay$ | $b$ | $h_t$ | $b$ | $0$ | $0$ |
| $ytayz$ | $b$ | $h_a$ | $b$ | $0$ | $0$ |
| $tayzy$ | $b$ | $b$ | $b$ | $0$ | $0$ |
| $ayzyt$ | $b$ | $b$ | $h_z$ | $0$ | $0$ |
| Coefficient | $89/3$ | $4$ | $-22$ | $185/9$ | $10/3$ |

If the two $y$'s form a pair, its product acts on the middle input by $L$, giving the displayed $h_z,h_t,h_a$. When they are on different outer pairs, both pairs are common and their projections on $W$ each contribute a factor $\beta$. If one $y$ is central, the argument paired against the changing outer pair is $F_y^2$ applied to the remaining input, again giving a factor $\beta^2$ on $W$. For the metric terms, only pairing both $y$'s allows the cubic factor to change.

Combining all terms gives

$$
-22 h_z+4 h_t+4 h_a+
\left(\tfrac{10}3\|y\|^2+542\beta^2\right)h_0=0,
$$

where $542=5(89/3)+3(4)+4(-22)-2(644/3)+899$. Permute $z,t,a$ to obtain $h_z=h_t=h_a$. Substitution and self-adjointness of $L$ imply

$$
L|_W=\left(\tfrac5{21}\|y\|^2+\tfrac{271}7\beta(y)^2\right)I_W.
$$

Indeed $h(Lz,t,a)=(z,L H_t a)$ and the vectors $H_t a$ span $W$.

Thus $U$ is closed under products by polarization, and

$$
\beta(y*y')=c(y,y')+d\beta(y)\beta(y'),\qquad c=5/21,\quad d=271/7.
$$

If $U$ contains any nonzero $y$, the functional is nonzero by its value at $y*y$. Let $r\in U$ be its Riesz vector. Then

$$
\frac{f(r,r,r)}{\|r\|^3}=\frac{\beta(r*r)}{\|r\|^3}
=\frac{c}{\|r\|}+d\|r\|\ge2\sqrt{cd}=\sqrt{5420/147}>6.
$$

This contradicts the upper bound proved next. In particular the transported cubic in §2 is the original one. More generally any two distinct tables satisfying these hypotheses have no nonzero $y$ acting by a scalar on the support of their difference.

## 4. The first five traces force a strict upper bound

The [sharp primary bound](SharpSign.md#3-one-nonnegative-polynomial) already suffices for §3. Here is an independent estimate using only the displayed moments.

Let $M$ be the maximum absolute cubic value on the real unit sphere. The maximum of $(x,y*y)$ over unit pairs equals $M$. To check this, choose a maximizing pair $x,y$ with largest $(x,y)$, nonnegative by changing the sign of $y$. If the pair maximum is $m>0$, then $F_y y=mx$. By self-adjointness and the definition of $m$ we have $\|F_y\|_{\mathrm{op}}\le m$, so $F_yx=my$ by equality in the norm bound. Then $(y,(x+y)*(x+y))=m\|x+y\|^2$. Unless $x=y$, the new maximizing pair $y,(x+y)/\|x+y\|$ has larger inner product. This proves the assertion.

Take a maximizing unit vector $u$ with $F_u u=Mu$. Assume $M\ge6$. For a unit eigenvector $z\perp u$ of $F_u$ with eigenvalue $\lambda$, we have $|\lambda|\le M$. The fourth trace gives

$$
0\le\|F_u F_z\|_F^2=\operatorname{tr}(F_u^2F_z^2)
=\tfrac{496}3 M\lambda+\tfrac{148}3\lambda^2+\tfrac{965}9.
$$

For $-M\le\lambda\le -1$ the right side is at most $-116 M|\lambda|+965/9<0$. Hence $p(t)=(t+1)t^2(t-1)^2$ is nonnegative on the entire spectrum, and $p(M)\le\operatorname{tr}p(F_u)$.

The first five traces instead yield $\operatorname{tr}(F_u^5)=175M^3/3+1075M/9$, $\operatorname{tr}(F_u^4)=644M^2/3+2050/9$, $\operatorname{tr}(F_u^3)=899M$, and $\operatorname{tr}(F_u^2)=A$. At $M=6+x$ the difference $p(M)-\operatorname{tr}p(F_u)$ is

$$
\tfrac{15424}9+\tfrac{23180}9x+\tfrac{3275}3x^2+\tfrac{830}3x^3+29x^4+x^5>0.
$$

This contradiction proves $M<6$ solely from the traces and positivity.

## 5. Why one iteration fails

Choose a unit vector $v$ and one unit eigenvector $u$ of $F_v$. Reflection $R$ negating $u$ and fixing $u^\perp$ commutes with $F_v$. Thus $Q(R)v=v$. If $R$ or $-R$ were a symmetry, choose any nonzero $z$ in its negative eigenspace. Then $F_z$ interchanges the two eigenspaces, one of which is a line. Its rank would be at most two, contradicting §2. This gives failure even for orthogonal input.

## Verification and limits

The script `python3 -B check_saturation.py` verifies the cyclic expansion and rational constants. The proof assumes the stated mixed traces. Neither equality result gives a reason for saturation away from the two scalar signs.
