# Three tests on intermediate products

Calculation for review. Assume the [positive primary trace laws](../../../Notes/SharpSign.md). Use the notation of [the earlier commutator test](../../Averages/SkewTrace.md), with $L$ in the normalization of [Reviewer 2](../../Averages/Reviewer2.md). All block indices below are transverse. We use $Y=\sum_j y_jP_j$, zero on the radial line, $D=pI+qX$, $w_i=p+qr_i\ge0$ on transverse vectors only. In particular $p+qa$ may be negative. Include the radial vector $v_0=x/\sqrt n$ in every unrestricted sum.

## 1. Remove the known skew direction in each block

Set $C_i=[Y,F_i]$, $Z_i=xv_i^t-v_ix^t$. In the semidefinite inner product $[B,C]=\langle B,(K+I/3)C\rangle_F/2$,
$$
K(Z_i)=[X,F_i],\qquad [Z_i,Z_i]=a r_i-r_i^2+n/3=h_i(2-h_i).
$$
This follows by symmetry of the cubic and $Xv_i=r_iv_i$. Sum $[C_i,Z_i]$ over the $d_i$ basis vectors of block $i$, reusing the block index. Expanding the two commutators gives
$$
\sum_{j} B_{ij} y_j,\qquad B_{ij}=r_j U_{ij}-H_{ij}-\delta_{ij}d_i r_i/3.
$$
Indeed the first two terms come from summing $(y_j-y_k)(r_j-r_k)f_{ijk}^2/2$ over all slots including the radial slot. The last is the radial row of $Z_i$. Thus with $m_i=d_i h_i(2-h_i)$,
$$
L(p,q)\succeq B^t\operatorname{diag}(w_i/m_i)B.
$$
A zero denominator forces its row of $B$ to vanish and that term is omitted. The upper skew test replaces $L$ by $282$ times the weighted half norm minus $L$, $m_i$ by $282nd_i-m_i$ and $B$ by $-282\operatorname{diag}(d_i r_i)-B$. [Exact checker](projection.py). The observed kernels include $1,r,r^2,r^3$ on the lower side and $1,r$ on the upper side. The code tests the full matrices.

## 2. The intermediate product matrix itself

Take $M=K(Y)=\sum_j y_j\sum_{u\in j} F_u^2$. It is the same intermediate matrix occurring in the reviewer's $R$ paths. Keep its column norms separately by energy and remove the known trace on each block. This gives
$$
0\le \sum_i w_i\Big[\|M P_i\|_F^2-\operatorname{tr}(MP_i)^2/d_i\Big]
=\operatorname{tr}(DM^2)-(p+qa)\|Mv_0\|^2-
\sum_i \frac{w_i}{d_i}\left(\sum_j U_{ij}y_j\right)^2.
$$

Write $z_j=\sum_{u\in j}u*u$, $V_{jk}=(z_j,z_k)$ and $J_{jk}=(z_j,Xz_k)$. The radial subtraction uses $Mv_0=\sum_j y_j r_j z_j/\sqrt n$. For $u,v$ in blocks $j,k$ put $b=r_j,c=r_k,e=\delta_{jk}d_j,D_0=d_jd_k$. Suppress subscripts $jk$ from $U,H,V,J$. The two matrices needed for the first term are
$$
\begin{aligned}
\sum_{u,v}\operatorname{tr}(F_u^2 F_v^2)
&=\tfrac{148}3 U+\tfrac{496}3 V+\tfrac{965}9D_0+\tfrac{1085}9 e,\\
\sum_{u,v}\operatorname{tr}(X F_u^2 F_v^2)
&=\tfrac{47}3(b+c)U-18H+\tfrac{23}3(b+c)V+\tfrac{89}3J
 +\tfrac{185}9(b+c)D_0+\tfrac{275}9 b e.
\end{aligned}
$$
Use cyclic order $(x,u,u,v,v)$ in the fifth identity. For each tree, a central $x$ gives $J$ or $H$, while an end $x$ gives $b$ or $c$ times $U$ or $V$. Adjacent metric pairs give $(b+c)D_0+be$ and nonadjacent ones $3be$. The alternating remainder vanishes. [Exact checker](paths.py).

**A short obstruction on two proposed arrays.** Apply this inequality with $p=23/30$, $q=-1$, $y_j=r_j^4(9-19r_j+12r_j^2)$ to [example1](../array/example1.py) and [example2](../array/example2.py). Write $z_j=d_jr_jx/n+s_j$ and $S_k=\sum_j r_j^k s_j$. The [seventh variations](../../Cubic/Global.md) and the checked zero-defect row of each candidate give $(s_i,S_5)=0$ for every $i$, hence $S_5=0$ and $4S_6=(5aI+2X)S_5=0$. Lower $S_k$ vanish by the first five traces. Consequently the only unknown correction to the displayed test over $s=0$ is $144(a-p)\|S_7\|^2/n$.

Use the [existing Gram upper bound](../../Averages/Common.md) on the vector of values of the monic Chebyshev polynomial of degree seven on $[\min r,\max r]$. Lower moments vanish, so this bounds exactly the required $\|S_7\|^2$. [Exact evaluation](candidates.py) gives upper bounds below $-1.35$ and $-0.127$ respectively. Neither prescribed array is realizable. For a convex mixture with weights $\theta,1-\theta$ the only deviation from the interpolated upper bound is
$$
\theta(1-\theta)\sum_i \frac{p-r_i}{d_i}\left(\sum_j (U^{(1)}-U^{(2)})_{ij} y_j\right)^2 .
$$
The coefficient is below $0.048$, so even the mixed upper bound is below $-0.115$. This excludes their full segment. The different arrays [final1](../array/final1.py) and [final2](../array/final2.py) pass the path test.

## 3. Optional symmetric test

Replace $C_i$ by $YF_i+F_iY$ and use $K+\rho I$ with $\rho=7/3,-155/3$. After removing the metric and all slice directions the form has sign $\operatorname{sgn}(\rho)$. In the half Frobenius pairing, the two trace terms of the old signed contraction now add. Remove the radial slice explicitly using $C_0=2YX/\sqrt n$. Scalar and slice projections on transverse $i$ use $\operatorname{tr} C_i=2(z_Y,v_i)$ and $\operatorname{tr}(C_i F_j)=2M_{ij}$. Thus the latter squared norms are computed by §2 before subtracting the diagonal traces. Lastly project onto the residual of $xv_i^t+v_ix^t$ after subtracting $2r_i F_i/A$, exactly as in §1. [Both tests](all_channels.py) pass on the Ising and six-energy saddle controls. This is a further necessary condition with no claim of independence.

All scripts run with Python 3 and `-B`. The checks use rational arithmetic. The two principal tests can be evaluated with the same unknown $V,J$ as in the commutator test.
