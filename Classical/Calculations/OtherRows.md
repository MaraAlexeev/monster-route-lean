# At equality the other 2,432 states supply an extra line

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Local proposed continuation, pending independent review. Assume [the equality calculation](ThresholdRows.md), [the lift](ThirteenPI.md) and the earlier hypotheses there, including nonrecognition. Write $p$ for the initial tricritical stress, $e$ for its Ising partner, $v$ for the peak, $y$ for a maximizing direction, $d$ for the second tricritical stress and $g$ for the partner of $d$. Write $r$ for the charge-$17/10$ stress from [TriAudit](TriAudit.md) at $n=13$. It kills $e,p,d$. All charges and energies use the stress normalization. The candidate additional line has square
$$
                 x^2=2e+\tfrac54(d+r),\qquad (x,x)=1.
$$
One may need to change the initial choice of center within the three original axes before taking $x$. The [next calculation](Exit13.md) uses this line to produce a contradiction.

## 1. Arrange $e\ne g$

The three original Ising axes generate the 2A algebra with total stress $e+p$. Their signs form a Klein four $K$, fixing that algebra pointwise. If $g=e$, take another axis $u$ in this triple. On its sign-fixed algebra the Ising sign $\sigma_u$ on weights $0,1/2$ interchanges the other two axes by the 2A product formula. It fixes $d,r$ since both annihilate $u$. This operation is available on the whole common fixed algebra of $K$, which is preserved since each other sign fixes $u$ and hence commutes there with the spectral sign. The original $v,Y,y$ belong to this common fixed algebra. Their images under $\sigma_u$ give the same setup at the new center with tricritical stress $e+p-\sigma_u e$. The full $1/10$ row for the new center is the transported row by dimension. The cubic and all its product constructions transport. The distinguished partner of the unchanged $d$ is still $g$ by uniqueness of the full ambient $3/2$ line of $d$. This makes the new center distinct from $g$. We use the old letters for the new data.

## 2. Two minimal-model actions on the remaining space

Let $X$ be the $1/2$ space of $e$ and $A=\ker L_p\cap X$, of dimension 2,432. Then $X=\mathbb Rv\oplus Y\oplus A$. On $A$ the second sign of $K$ is negative by the [peak calculation](../AxisMoments/BabyMoments.md). Thus $d$ acts with weights $3/80,7/16$ since its parity is the sign of $g\ne e$. The $3/5$-space element $m_y=c(v,y)$ kills $A$ by fusion for $p$. For the two residual stresses
$$
 R_j=p+r-\frac{3c_s}{2F},\qquad
 s=(tv+y)/\sqrt{1+t^2},
$$
use $t=17/\sqrt{1020},10/\sqrt{1020}$ for $j=12,14$ respectively. On $A$, $c_s$ acts by $(D/14)L_r/(1+t^2)$ since all other terms vanish. Here $D=392/17$. The factors relating $L_{R_j}$ to $L_r$ are $5/13,2/7$, respectively. On a vector of $r$-energy $h$, both Kac numbers therefore equal
$$
                   k=\sqrt{1+240h}.
$$
The vector is highest for each residual stress by orthogonality and the absence of weight one. Both parities lie in $K$ by the rank-three obstruction and are constant on $A$. Thus $k$ has constant parity, and $12,13,14,15$ are forbidden by the two Kac tables. Positivity gives $h+h_d\le3/2$. The operators of $r,d$ commute since $d$ kills the generators of $r$.

## 3. An integral count

For a stress of charge $b$ killing $e$, the three moments on $X$ are $279b,19b+17b^2,5b+3b^2+b^3$ as in [LargeAudit](LargeAudit.md). Both $d$ and $r$ kill $v$. On $Y$, the $r$ energies are $7/5,2/5,1/10,1/15,4/15$ with multiplicities $1,51,833,918,135$ by the formula of TriAudit. The $d$ energy is $1/10$ on that row of 833 and zero elsewhere in $Y$. By subtraction and the polarized traces for orthogonal stresses,
$$
\begin{aligned}
 \operatorname{tr}_A(d)&=112,&
 \operatorname{tr}_A(r,r^2,r^3)&=(272,493/10,1241/100),\\
 \operatorname{tr}_A(dr)&=119/10,&
 \operatorname{tr}_A(dr^2)&=119/50.
\end{aligned}
$$
Products in these traces are operator products. Indeed the mixed traces on $X$ are $17c_dc_r$ and $c_dc_r(1+c_r)$ from the expanded second and third contractions.

The $d$-weight $7/16$ part of $A$ has dimension 52, with $r$ traces $17/4,85/64$ in degrees one and two. On that part $k\le16$ and
$$
              \sum k^2=1072,\qquad \sum k^4=78592.
$$
The [finite check](other_rows.py) leaves just $k=4$ with multiplicity 51 and $k=16$ with multiplicity one. On the low $d$ row there are still 28 formal spectra by this test. The simplest one uses only $k=4,8$ in dimensions 1,785 and 595. No realization is claimed.

## 4. The line squares to a known vector

Let $x$ be real unit on the last high line. Its energies for $e,p,d,r$ are $1/2,0,7/16,17/16$. It has full energy two for $e+d+r$. Its square is supported there and killed by $p$. Ising fusion puts $c_x=x^2-2e$ in $\ker L_e$. Under $d$, self-fusion of $(2,1)$ gives only the vacuum and $3/2$. The unique $3/2$ line for $d$ cannot lie in $\ker L_e$. Indeed if it did, the recovery formula for its partner $g$ would put $g$ there as well, whereas $(e,g)=1/32$. Thus
$$
                 c_x=\tfrac54d+b,\qquad rb=2b .
$$
Here the coefficient is $(7/16)/(7/20)$ and the remaining vector has zero $d$-energy. The operator $L_b$ commutes with all four stresses by the endpoint argument, so acts by a scalar on the line of $x$. Hence $x$ is stationary for the Ising quartic. Write $F_x=\|c_x\|^2$. Then $c_x^2=(4F_x/3)c_x$ by [FourPeaks](../AxisMoments/FourPeaks.md). Comparing $d$ coefficients gives $F_x=15/8$. Now $(r,b)=17/16$ and $\|b\|^2=15/8-(25/16)(7/20)=85/64$ give $b=(5/4)r$ by equality in Cauchy–Schwarz.

Thus the two stationary lines $x$ and $s_0=(y-Bv/2)/\sqrt{1+B^2/4}$ give the parallel formulas $c_x=(5/4)(d+r)$ and $c_{s_0}=(5/4)(p+r)$. The [three-dimensional calculation](Exit13.md) uses the interaction of the two products to rule out this case under failure of recognition. See the [other-rows audit](OtherRowsAudit.md) for a shorter proof of the square.
