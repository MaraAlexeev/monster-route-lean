# Independent check of the exit at thirteen

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Verdict.** Under the stated inputs of [OtherRows](OtherRows.md), including nonrecognition, I find a contradiction. The new vector is stationary on the full Ising half-energy sphere and its value is $35/9$. This excludes equality in [ThresholdRows](ThresholdRows.md) under nonrecognition. It does not force the initial stress or a lower bound on the cubic.

## Recentring

When $g=e$, choose another axis $u$ in the triple. On the common fixed algebra of $K$, only the Ising families $0,1/2$ occur for $u$. Fusion makes the sign of the latter an orthogonal automorphism there. Indeed every element of $K$ fixes $u$ and preserves its spectral decomposition. On weight two this sign sends $e$ to $e+u-4ue$, the third axis, as follows by splitting off the component $u/8$. It fixes $d,r$ since both kill $e,p,v$. They belong to the fixed algebra because they kill all three axes.

The entire $\mathbb Rv+Y$ is fixed by $K$ by [BabyMoments, (4)](../AxisMoments/BabyMoments.md#the-ceiling-and-the-angles). Its image realizes the new peak and all 1,938 transverse directions by the same dimension formula. Thus the cubic and the actions of $d,r$ there transport exactly. The partner of $d$ is still the **old** $e$ by ambient uniqueness. There is no need to transport the ambient $3/2$ line of $d$ or the old space $A$. Recompute $A$ at the new center, where $\tau_g$ is negative on it.

## The high line without enumeration

I recover the two residual factors $5/13,2/7$ and the stated traces. In particular the mixed third trace uses the [expanded contraction](FourB.md#trace-inputs-and-dimensions), giving $c_dc_r(1+c_r)$ for $dr^2$. On the high $d$ row the first three moments of $k^2$ are $52,1072,78592$. Constant parity excludes odd $k$ since $1072\not\equiv52\pmod8$. Put $z=k^2/4$. The moments are now $52,268,4912$, so $\sum(z-4)^2=3600$. One $k=16$ exhausts this sum and forces all others to be $4$.

Without $16$, the two Kac exclusions and the energy bound leave $z\in\{1,4,9,16,25\}$. Let $N$ count $25$. In $\sum(z-1)(z-4)=3780$ all terms are nonnegative and only the term $504$ at $25$ is nonzero modulo five. Hence $5\mid N$ and $N\le7$. But $\sum(z-1)(z-16)=1188\le216N$, forcing $N\ge6$. This proves the asserted unique line.

The square argument also checks. If the $d$-energy $3/2$ line were in $\ker L_e$, its square and $d$ would put $g$ there, contradicting $(e,g)=1/32$. The remaining $b$ has zero energies for $e,p,d,\omega-r$, so its multiplication preserves the whole joint line. The stationary square identity then gives $F_x=15/8$ and Cauchy equality gives $c_x=5(d+r)/4$.

## Full gradient

Write $P(i,j,k)=A_{c(i,j)}k$, symmetric in all three arguments by full quartic symmetry. Since $m_y y=\mu(v+B y)$ by the block formula and $c_y=2p/7+B m_y+(D/14)r$, one has
$$
C_y v=\mu(v+B y),\qquad C_y y=\mu Bv+(1713/595)y,\qquad C_y x=(7/4)x.
$$
Here $m_y x=0$, so $P(v,y,x)=0$. The new square gives $C_x v=0$, $C_x y=(7/4)y$, $C_x x=(15/8)x$. Finally $C_v$ acts diagonally by $45/7,\mu,0$. These are ambient equalities in $X$.

Set $a=B/12$, $t=\sqrt{56/85}$ and $s=av+y+tx$. Dividing the three coefficients of $P(s,s,s)$ by $a,1,t$ respectively gives
$$
\frac{45}7a^2+3\mu+\mu B/a,\qquad
3\mu a^2+3\mu Ba+\frac{1713}{595}+\frac{21}4t^2,\qquad
\frac{21}4+\frac{15}8t^2 .
$$
All are $441/68$ at $B^2=108/85$. Since $\|s\|^2=567/340$, the normalized stationary value is $35/9$, strictly inside the first test of [FourPeaks](../AxisMoments/FourPeaks.md). This proves conditional recognition.
