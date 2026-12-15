# Every commutator gives a uniformly positive average of squares

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. For independent review. Assume the real table with the four mixed trace laws and the consequences of [GlobalSeven §2](GlobalSeven.md), checked in [SixthAudit](SixthAudit.md).

Let $Z$ be **any** unit Hilbert–Schmidt vector in the span of commutators of the full multiplication operators. Let $b_i$ be any orthonormal basis of the full space and put $A=\sum_i(Z b_i)^2$. Then
$$
 \boxed{\displaystyle L_A\ \ge\ \frac{43}{376} I+
             \frac{715}{3424}\,A A^*.} \tag{1}
$$
Here $A A^*$ denotes the rank-one outer product. This is a strict obstruction to obtaining a singular square by averaging singular directions as in [SaddleMean](SaddleMean.md). It does not preclude a singular individual square.

## Derivation

For arbitrary $y$ write $t=(y,j)/3$, $n=\|y\|^2$, $L=L_y$, $a=(A,y^2)$, $c=(A,y)$. Put
$$
 D=2\|LZ\|^2,\qquad E=(L Z L,Z),\quad
 m=\|W_y^* Z\|^2,\quad s=(T_y Z,Z),\quad v=(T_{y^2} Z,Z).
$$
All matrix norms are Hilbert–Schmidt. Shift the two identities (2) of GlobalSeven from the centered input $y-tj$ to the full input. I get
$$
\begin{aligned}
564D&=8n+576t^2+17v+144ts+5\|T_y Z\|^2+41m,\\
564E&=4n+288t^2-5v+72ts+7\|T_y Z\|^2-29m.
\end{aligned} \tag{2}
$$

Indeed on the centered input the scalar and primary-square terms have pairings $n-3t^2$ and $v-2ts+6t^2-n$. The transport is $T_y-3t I$. On the left, restoring the scalar row and column adds $2m/3$ in the first equation only, since $m=564\|Zy\|^2$. Adding $tI$ contributes $208t(s-3t)+1128t^2$ in the first and half that in the second.

Set $\ell=141/13$, $b=102/13$, and $R=(\ell/2)\Pi(LZ+ZL)$. Thus $T_y Z=R-btZ$, $s=\ell c-bt$ and $v=\ell a-bn/3$. Adding 29 times the first equation and 41 times the second eliminates $m$. The result after substitution is
$$
 0=-\frac{4644}{13}n-\frac{138672}{169}t^2+
 \frac{639576}{169}tc+288\ell a
 +432\|R\|^2-564(29D+41E).
$$
Use $\|R\|^2\le(\ell^2/4)(D+2E)$. The coefficients of $D,E$ after that substitution are $-617016/169,386340/169$. Since $E\le D/2$ by Cauchy, their contribution is at most $-423846D/169$. Finally $D\ge 2c^2$ because $c=(LZ,Z)$ and $\|Z\|=1$. Completing the square in $t$ gives
$$
 0\le -\frac{4644}{13}n+288\ell a-\frac{69795}{107}c^2 .
$$
This is (1). The [coefficient check](uniform_mean.py) uses exact fractions.

## Checks and next question

At $y=j$ in (2), $D=2$, $E=1$, $t=1$, $v=s=3$, $m=0$ and $\|T_y Z\|^2=9$. Both equalities hold. At the 2A test of SaddleMean the mixture is $(34j+130(e+b'))/141$, where $e,b'$ are the two perpendicular stresses there. Its minimum multiplication eigenvalue is $34/141$, attained on the complementary stress. In particular it passes the weaker scalar consequence in (1).

A geometric corollary is that the image of $Z$ cannot be contained in the zero space of any fixed nonzero stress. Indeed that stress would have zero quadratic value against $L_A$. Even concentration near that zero space is limited by (1). For an energy cutoff $0<h<2$ on a stress $e$, test (1) on $e$ and use $e^2=2e$. The mean energy $(A,e)$ is at least $43\|e\|^2/752$. Compare that quantity with the chosen cutoff before inferring a positive tail mass. No uniform tail estimate independent of the stress charge is asserted here.

Next ask whether the same lower bound, tested jointly on the exceptional two-plane and the transverse eigenspaces in SaddleMean, restricts the bad branch. The scalar lower bound by itself does not exclude that branch.


## No common annihilator, even without the square

A different combination gives an especially short result. Every nonzero commutator output, including any nonzero linear combination, has image whose common annihilator is zero. Quantitatively, for unit $Z$,
$$
 141\|L_y Z\|^2+1504\|Zy\|^2\ge \|y\|^2 .
$$
Indeed add five times the first equation of (2) and seventeen times the second, moving $288m$ to the left. The $v$ term disappears. The right side is at least
$$
 108n+7776t^2+1944ts+144s^2
 =108n+1215t^2+144(s+27t/4)^2
$$
by $\|T_y Z\|^2\ge s^2$. Use $E\le D/2$ on the left and divide by 108. Since $y=L_y j$ and $Z$ is skew, $\|Z y\|^2\le 3\|ZL_y\|^2=3\|L_y Z\|^2$. Thus
$$
 \boxed{4653\|L_y Z\|^2\ge\|y\|^2.}
$$
In particular the linear map $y\mapsto L_y|_{\mathrm{im}\,Z}$ is injective. The claim concerns all vectors in the image together. A single one may have a large annihilator.
