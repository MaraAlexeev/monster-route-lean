# A sharper bound near a maximum

Under the classical hypotheses of [SharpSign](../../../Notes/SharpSign.md), the maximum $M$ of the full cubic on the unit sphere satisfies
$$
c=8/M^2<207/40=5.175,\qquad M>\sqrt{320/207}.
$$
This improves the previous [bound of 5.19](../../Cubic/Peak.md) for arbitrary spectra. It leaves attainment of four open. The new estimate compares each product with the **sum** of three curvature deficits.

## 1. A bound for each pair of directions

Take $e=2p/M$ at a unit maximizer $p$. Use $t=c/12$, $x=e-c\omega/24$, $n=(x,x)=c(24-c)/48$, $a=2-2t$ and $X=F_x$. On the transverse space $\{e,\omega-e\}^\perp$, choose an orthonormal energy basis $v_i$ with $Xv_i=(h_i-t)v_i$. Here $0\le h_i\le1$ by Norton and second variation. Let $D v_i=\delta_i v_i$ for $\delta_i=1-h_i$, and $W_{ijk}=f(v_i,v_j,v_k)^2$ for the primary cubic $f$. The [seventh trace](../../Traces/Seventh.md) already gives $c<5.2$. Suppose $207/40\le c\le 26/5$.

Put $u=x/\sqrt n$. The primary maximum equals $\beta=a/\sqrt n$ at $u$. Replacing $x$ in $e$ by a vector of equal norm leaves every term involving $\omega$ unchanged. For a transverse unit $y$, let $\lambda=(y,Xy)/a$. Since $-1<\lambda\le1/2$, testing the primary maximum at $su\pm y$ with $s=\lambda/\sqrt{1-2\lambda}$ gives
$$
|f(y,y,y)|\le\beta(1+\lambda)\sqrt{1-2\lambda}.
$$
Use the limit as $s\to\infty$ at $1/2$. Now $1-2\lambda=2(y,Dy)/a$. Thus by homogeneity, with $K^2=9a/(2n)$,
$$
|f(y,y,y)|^2\le K^2 (y,Dy)\|y\|^4
\le \frac{K^2}{27\tau^2}\big((y,Dy)+2\tau\|y\|^2\big)^3\qquad(\tau>0).
$$
The last step is the arithmetic-geometric mean inequality. By the [symmetric trilinear norm argument](../../Cubic/Peak.md#1-almost-flat-directions-at-a-global-maximum) applied in the metric $D+2\tau I$, the same bound applies to the trilinear form on three unit vectors for that metric. Fixing $v_i,v_j$ and taking the squared dual norm in the third slot gives
$$
\sum_k\frac{W_{ijk}}{\delta_k+2\tau}
\le\frac{K^2}{27\tau^2}(\delta_i+2\tau)(\delta_j+2\tau).
$$
Choose $2\tau=\delta_i+\delta_j$. The two numerator factors sum to $6\tau$, so
$$
\boxed{\displaystyle\sum_k\frac{W_{ijk}}{\delta_i+\delta_j+\delta_k}\le K^2/3.}
$$
When both deficits vanish, let $\tau$ decrease to zero. The terms with zero denominator have zero numerator by the preceding bound and are omitted.

For **any** set $T$ of $d$ basis directions put $\Delta=\sum_{i\in T}\delta_i$. Restrict to $T$, multiply the pair bound by $\delta_i$ and sum over $i,j$. Symmetry lets us replace $\delta_i$ in the numerator by a third of the denominator. Consequently
$$
\sum_{i,j,k\in T} W_{ijk}\le K^2 d\Delta. \tag{1}
$$
Two extensions are useful. For arbitrary transverse unit vectors $y,z$, the pair bound holds with $W_{ijk}$ replaced by $f(y,z,v_k)^2$ and the first two deficits replaced by $(y,Dy),(z,Dz)$. In particular, fixing $y$ and taking $z$ in any one energy space gives a quadratic inequality on that entire space, including cross terms. Also, (1) holds for every transverse subspace with $\Delta$ the trace of the compression of $D$. Apply the proof to the restricted cubic and diagonalize the compressed operator.

The same proof gives the bound with fractional weights $0\le w_i\le1$ on each of the three slots, $d=\sum w_i$, $\Delta=\sum w_i\delta_i$. The third weight can only decrease the pair sum. The bound avoids assigning a triple to one of its three slots. Even using the old full-cubic estimate $K^2=9M^2/4$ would save a factor of three in (1).

## 2. The interval certificate

Use the trace calculation of [Peak §§2–4](../../Cubic/Peak.md) with the following constants. Put $A=4/15$, $B=3/5$, $H=471/500$, $T=\{i:h_i\ge H\}$ and
$$
g(h)=\frac{(h-A)(h-B)}{(1-A)(1-B)},\qquad l(h)=(3h-2)g(h),\qquad
\phi(h)=l(h)+2\max(g(h),0).
$$
Write
$$
D_i=\sum_{jk}W_{ijk}\big(l(h_j)-(g(h_j)-g(h_k))^2/2\big),\qquad
U(h_j)=\sum_{ik}W_{ijk}\frac{h_i(h_i-2/5)^2}{H(H-2/5)^2}.
$$
Then $\sum_{i\in T,k} W_{ijk}\le U(h_j)$. On $[H,1]$ one has $0\le g\le1$, $l-g^2\le1-h$. On $[0,H]$ one has $\phi\ge0$. Symmetrizing the multiplier of $D_i$ in $j,k$ bounds it by the indicator of $j,k\in T$ plus half an error per slot, $1-h$ inside and $\phi$ outside. Indeed for two outside slots drop the negative square, and otherwise use $g_jg_k\le1$ inside or $g_jg_k\le\max(g_{\mathrm{outside}},0)$ for a mixed pair. Thus
$$
\sum_{i\in T} D_i\le K^2d\Delta+1200\Delta+\sum_{j\notin T} U(h_j)\phi(h_j),
$$
using (1) and the verified $U\le1200$.

Set
$$
\begin{aligned}
P_c(h)&=h(1-h)(5/2+7c/24-26/15-h)(h-A)^2(h-B)^2,\\
L_c(h)&=(7616/5)h-14770h^2+49682h^3-67798h^4+31525h^5-592000 P_c(h).
\end{aligned}
$$
The scalar moments give $\sum h g^2\le12900$, $\sum P_c\le2.1$ and $\sum L_c>18000$. On the high interval $P_c\ge0.06(1-h)$ and $1-hg^2\le9(1-h)$. Hence $d\le12900+9(2.1/0.06)<13250$ and $K^2d+1200<35300$ by evaluating $K^2$ at $c=207/40$. Finally
$$
L_c(h_i)\le
\begin{cases}
-U(h_i)\phi(h_i)&h_i<H,\\
D_i-35300(1-h_i)&h_i\ge H.
\end{cases}
$$
Summing gives $\sum L_c\le0$, a contradiction.

[The rational checker](check.py) verifies the sixth trace calculation and all scalar and pointwise inequalities with Bernstein coefficients. As in the earlier proof, the unknown sixth moment cancels in $P_c$. After multiplication by $n$ where needed, the polynomial degrees in $c,h$ are at most nine each. Run `python3 -B Classical/Tests/BlockTests/peak/check.py` from the project root. [Output](check.txt). The optional coefficient search uses NumPy and SciPy and is unnecessary for verification.
