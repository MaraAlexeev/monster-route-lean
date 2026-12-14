# A global maximum forces a larger cubic value

**Proposed classical argument for review.** Assume the positive primary table and mixed trace laws of [SharpSign](../../Notes/SharpSign.md), including the repeated-input fifth trace. Write $Q(v)=(v^2,v)$ for the full cubic. Its maximum $M$ on the unit sphere satisfies

$$
 M>\sqrt{800/519},\qquad c=8/M^2<5.19 .
$$

The [seventh trace](../Traces/Seventh.md) gave $c<5.2$ even for a positive local maximum. The numerical improvement is small. The new step uses the cubic away from its maximizing direction and allows arbitrary transverse eigenvalues.

Near the old endpoint many directions have almost zero second derivative. A large cubic on their span would produce a better maximum. Yet a trace calculation forces a large sum of squared products inside that very span. The two estimates conflict.

## 1. Almost flat directions at a global maximum

Take a unit maximizer $p$. Put $e=2p/M$, so $e^2=2e$. On the complement of $e,\omega-e$ take orthonormal eigenvectors $v_i$ of multiplication by $e$. Their eigenvalues $h_i$ lie in $[0,1]$ by Norton and the second variation. There are 196,882 of them. Set

$$
 W_{ijk}=(v_i v_j,v_k)^2,\quad H=49/50,\quad T=\{i:h_i\ge H\},\quad
 d=|T|,\quad \Delta=\sum_{i\in T}(1-h_i).
$$

Suppose $5.19\le c\le5.2$. For a transverse unit vector $v$, write $h=(ev,v)$. Test maximality at $t p\pm v$ with $t=h/(2\sqrt{1-h})$, taking the limit at one. Then

$$
 |Q(v)|\le M((1+t^2)^{3/2}-t^3-3ht/2)
 = M(1+h/2)\sqrt{1-h}.
$$

On any subspace the maximum absolute value of a symmetric trilinear form on three unit vectors equals its maximum absolute cubic. Diagonalize in two slots and choose a maximizing triple $(u,u,v)$ with largest possible $|(u,v)|$. Orient the vectors and the form so $(u,v)\ge0$ and the value is $C\ge0$. The linear forms in the remaining slot at $(u,u)$ and $(u,v)$ are represented by $Cv$ and $Cu$. Replacing the triple by $(w,w,u)$ with $w=(u+v)/\|u+v\|$ preserves $C$ and increases the overlap unless $u=v$.

In each ordered triple in $T$ choose a slot of smallest energy. If this is the first slot, fix $i,j$ with $h_j\ge h_i$ and sum over $k$ of energy at least $h_i$. The sum is a squared vector norm in that subspace, bounded by $9M^2(1-h_i)/4$ by the preceding argument. Allow three choices of smallest slot, overcounting ties. Thus

$$
 \sum_{i,j,k\in T}W_{ijk}\le (27/4) M^2 d\,\Delta . \tag{1}
$$

## 2. A trace that detects products inside the same subspace

Put $A=4/15,B=3/5,q=(1-A)(1-B)$ and

$$
 g(h)=(h-A)(h-B)/q,\qquad l(h)=(3h-2)g(h).
$$

Write $g_j=g(h_j)$ and likewise for $l$. Define

$$
 D_i=\sum_{jk}W_{ijk}\big(l_j-(g_j-g_k)^2/2\big),\qquad
 U_c(h_j)=\frac{\sum_{ik}W_{ijk}h_i(h_i-2/5)^2}{H(H-2/5)^2}.
$$

The trace estimates are

$$
 D_i\ge155\quad(i\in T),\qquad \sum_{i\in T,k}W_{ijk}\le U_c(h_j)\le1200. \tag{2}
$$

The middle inequality holds because the weight is nonnegative and at least one on $T$. We give the trace calculation below.

## 3. The contradiction

On $T$, $0\le g\le1$ and $l-g^2\le1-h$. Outside $T$ put $\phi=l+2\max(g,0)$, which is nonnegative because $g<0$ only between $A,B$. The symmetrized multiplier in $D_i$ is

$$
 g_jg_k+\tfrac12(l_j-g_j^2+l_k-g_k^2).
$$

It is at most the indicator of $j,k\in T$ plus half the sum of two errors, one per slot. The error is $1-h$ on $T$ and $\phi$ elsewhere. For two outside slots drop the original negative square. For one outside use $g_jg_k\le\max(g_{\mathrm{outside}},0)$.

The scalar estimates below give $d\le13000$. Summing $D_i$ over $T$ and using (1), (2) and $(27/4)(8/5.19)13000+1200<138000$ gives

$$
 155d-138000\Delta-\sum_{j\notin T}U_c(h_j)\phi(h_j)\le0. \tag{3}
$$

One polynomial suffices to disprove (3). Let

$$
 P_c(h)=h(1-h)(5/2+7c/24-26/15-h)(h-A)^2(h-B)^2,\qquad
 L_c(h)=102h-558h^2+610h^3-1500000P_c(h).
$$

On $[0,H]$ we have $L_c\le-U_c\phi$. On $[H,1]$ we have $L_c\le155-138000(1-h)$. But the power sums give $\sum_i L_c(h_i)>50000$.

For the dimension bound, the same sums give $\sum_i h_i g_i^2\le12890$ and $\sum_i P_c(h_i)\le0.85$. On $T$, $P_c(h)\ge0.09(1-h)$ and $1-hg^2\le9(1-h)$. Hence $d\le12890+9(0.85/0.09)<13000$.

## 4. Checking the trace estimates

Put $t=c/12, n=c(24-c)/48,a=2-2t, x=e-c\omega/24, X=F_x,Y=F_{v_i}, r=h_i-t$. All matrices here act on the primary space. With $r_j=h_j-t$ put $C_{uv}=\sum_{jk}W_{ijk}r_j^u r_k^v$. For $u+v\le3$ use the six mixed traces in [MixedMaximum](../../AxisMoments/MixedMaximum.md), subtracting the row and column on $x/\sqrt n$. The only higher combination needed is

$$
 C_{40}-C_{22}=\operatorname{tr}(X^4Y^2-X^2YX^2Y)-r^2(a^2-r^2)^2/n .
$$

The [six-input calculation](global/mixed_trace.py) gives the trace on the right as

$$
 (116nar/3+77n^2/9-23nr^2/3+38na^2/3+37a^3r+16ar^3-53r^4)/3 .
$$

It verifies this by squaring a tensor relation symmetric in four inputs and in the two remaining inputs. Each closed contraction uses at most twelve cubic vertices. Positive definiteness turns the zero squared norm into an identity. On specializing, the cubics on the path between the two marked leaves contribute powers of $r$, the remaining products powers of $a$. With $u=2t-A-B$, the half-square sum in $D_i$ is

$$
 [ C_{40}-C_{22}+2u(C_{30}-C_{21})+u^2(C_{20}-C_{11}) ]/q^2 .
$$

[Exact checks](peak/check.py) use rational arithmetic and Bernstein coefficients on intervals and rectangles, splitting at the two roots of $g$ and at $H$. The sixth moment cancels against the seventh exactly as in the earlier proof. No grid of allowed energies is assumed.

**Limit.** This rules out a continuous interval of possible maxima near the previous lower bound. It leaves open a maximum of 2 and the main question of attainment of 4.
