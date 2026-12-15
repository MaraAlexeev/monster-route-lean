# Checking the change of center and the extra line

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December. **The extra line in [OtherRows](OtherRows.md) is forced, and the proposed three-vector combination excludes index thirteen.** This is conditional on the equality support, the [lift](ThirteenPI.md), the hypotheses of [TriAudit](TriAudit.md) and the cited Ising results. It gives no existence claim for the initial peak.

## Changing the center

The spectral sign $\sigma_u$ is an isometric product automorphism on $V^{\tau_u}$ by the Ising fusion rule on $0,1/2$. It preserves $V^K$ because $K$ fixes $u$. The $2A$ product formula gives $\sigma_u e=u+e-4ue$ and the sum of the axes is $5(e+p)/4$, so the total stress is fixed. Both $d$ and $r$ kill the triple and stay fixed. The original $v,Y$ are in $V^K$ by [BabyMoments, equation (4)](../AxisMoments/BabyMoments.md). Their images therefore transport the peak, the entire half-energy $1/10$ row by dimension 1,938, and its cubic including the maximum.

There is no need for an ambient extension of $\sigma_u$. In fact if $g=e$, the unique $3/2$ line of $d$ is outside $V^K$. Otherwise the recovery formula would force $\sigma_u$ to fix $g$. The unchanged $d$ still has its original ambient partner. With the new letters $\tau_g$ is negative on all of $A$, since the two signs other than $\tau_e$ agree there.

## The forced line by congruences

The $p$-fusion of $m_y$ with $A$ would give $3/5$ inside $X$, absent by the peak spectrum. The two residual factors thus agree with the draft. Each residual sign is scalar on $A$ since it belongs to $K$. The Kac number $|(j+1)i-jl|$ is divisible by neither $j$ nor $j+1$, excluding $12,13,14,15$. The expanded mixed traces give $(119/10,119/50)$ on $A$ after subtracting $833/100,833/1000$ respectively. Applying $(L_d-3I/80)/(2/5)$ to isolate the high row gives the moments $52,17/4,85/64$ of $L_r$. I also ran [the rational check](other_rows.py) and got the stated counts.

On the high row odd $k$ would give $\sum k^2\equiv52\pmod8$, impossible since the sum is $1072$. Thus $z=k^2/4$ lies in $\{1,4,9,16,25,64\}$ and its first two sums are $268,4912$. A single $64$ exhausts $\sum(z-4)^2=3600$. If absent, the counts $a,b,c$ at $4,9,16$ satisfy
$$
 63a+128b+135c=\sum(z-1)(25-z)=756.
$$
Modulo nine and the size bound give $b=0$, then modulo seven gives $c=0$. Hence $a=12$. The remaining forty entries at $1,25$ would require $24N_{25}=180$. This proves uniqueness without the low-row search.

## A shorter proof of the square

For **every** high-row unit $w$, $c_w=w^2-2e$ lies in $\ker L_e$. Since $e,d$ commute as actions, the $d$-fusion argument applies inside that kernel. The $3/2$ line is excluded by the partner formula and $(e,g)=1/32$. The vacuum channel at ambient weight two gives $c_w=5d/4+b_w$ with $db_w=0$. Pair [BabyMoments, equation (3)](../AxisMoments/BabyMoments.md) with $d$ to obtain
$$
 \frac{35}{32}=(d,c_w^2)
 =\frac43(dw,C_w w)=\frac43\,\frac7{16}\|c_w\|^2 .
$$
Consequently $\|c_w\|^2=15/8$ and $\|b_w\|^2=85/64$. For the distinguished unit $x$ at $k=16$, $(r,b_x)=17/16$ saturates Cauchy–Schwarz since $\|r\|^2=17/20$. This proves $b_x=5r/4$ directly.

## Checking full stationarity

Put $s=av+y+bx$ with $a=B/12$, $b=\sqrt{56/85}$. Full four-slot symmetry makes $(i,j,k)\mapsto A_{c(i,j)}k$ symmetric as an $X$-valued map. Its all-distinct term is $A_{m_y}x=0$. We have $C_vx=C_xv=0$, $C_yx=7x/4$ and $C_xy=7y/4$ by the two square formulas. Also $A_{m_y}y=\mu(v+By)$ by $K$ and compression. Thus $C_yv=\mu(v+By)$ and $C_yy=\mu Bv+(1713/595)y$, with no perpendicular component.

The three coefficients of $C_s s$ divided by $a,1,b$ are
$$
 \frac{45}7a^2+3\mu+\frac{\mu B}a,\qquad
 3\mu(a^2+aB)+\frac{1713}{595}+\frac{21}4 b^2,\qquad
 \frac{21}4+\frac{15}8 b^2 .
$$
All equal $441/68$ at $B^2=108/85$. Since $\|s\|^2=567/340$, normalization gives the stationary value $35/9$ strictly inside the [FourPeaks](../AxisMoments/FourPeaks.md) interval. This contradicts nonrecognition.
