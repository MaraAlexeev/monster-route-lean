# A global bound for the cubic of a positive multiplication table

**Classical research draft · 15 December 2026 · AI-generated for expert review**

## Abstract

Let $M$ be the largest value of $(x^2,x)$ on the unit sphere of a real commutative algebra with a positive definite invariant inner product and the dimension, unit normalization and four mixed primary trace identities of the Griess algebra. We obtain $8/M^2<5.178$ by comparing two estimates for the same weighted sum of squares. At a maximum we bound the weighted sum of squared cubic coefficients in directions of small curvature. Two sixth-degree identities give an incompatible lower bound if $8/M^2$ lies in $[5.178,5.2]$. The point of the argument is that a putative multiplication must satisfy both estimates in the same eigenbasis. This gives a stronger obstruction than testing possible eigenvalues alone. The desired equality $M=4$ remains open.

## 1. Hypotheses and theorem

We work on a real commutative algebra $B$ of dimension $196884$ with positive invariant inner product, unit $j$ of squared norm three and $\omega=2j$. Invariance means $(xy,z)=(x,yz)$. We write $L_x y=xy$. On $P=j^\perp$ take the four ordered mixed trace identities for the orthogonal projections of $L_x$ to $P$ given in [the normalization](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space). We use the [consequences of the four laws](../Reconstruction/Foundations.md), including Norton's inequality $(x^2,y^2)\ge\|xy\|^2$, the bound $M\le4$, and the fifth identity with a repeated argument. No group action on $B$ is assumed.

**Theorem 1.** Put $F(x)=(x^2,x)$, $M=\max_{\|x\|=1}F(x)$ and $c=8/M^2$. Under these hypotheses,

$$
  \tfrac12\le c<\tfrac{2589}{500}.
$$

*Reduction.* Testing $j/\sqrt3$ gives $M>0$. At a maximizing unit vector $q$ we have $q^2=Mq$ by differentiation. Then $e=2q/M$ satisfies $e^2=2e$ and $2\|e\|^2=c$. Set $f=\omega-e$, so $ef=0$. The [seventh-trace bound](../Tests/Traces/Seventh.md) gives $c<26/5$ already at a local maximum. It suffices to exclude the closed interval $[5.178,5.2]$. All terminating decimals below are exact.

Take an orthonormal eigenbasis $u_i$ of $L_e$ on $V=\langle e,f\rangle^\perp$, with eigenvalues $h_i$. Norton gives $h_i\ge0$. The constrained second derivative along $u_i$ is $3M(h_i-1)$, hence $h_i\le1$. Write

$$
 d_i=1-h_i,\qquad D=I-L_e|_V,\qquad W_{ijk}=(u_i u_j,u_k)^2.
$$

The array $W$ is symmetric in all three slots. For any $0\le p_i\le1$ let $P_0=\operatorname{diag}(p_i)$ and set

$$
 N=\sum_i p_i,\qquad H=\sum_i p_i d_i,\qquad
 T=\sum_{i,j,k}p_i p_j p_k W_{ijk}.
$$

We will choose weights that give high mass $N$ but small total curvature $H$.

## 2. The upper bound uses the entire sphere

**Lemma 2.** For every such choice,

$$
 T\le M^2(9NH/4+3H/2).
$$

*Proof.* For a unit $v\in V$ put $h=(ev,v)$. Compare $F$ at $a q\pm\sqrt{1-a^2}\,v$ with $M$. Since $(q^2,v)=0$ and $(q,v^2)=Mh/2$, taking $a=h/(2-h)$ gives

$$
 |F(v)|\le M(1+h/2)\sqrt{1-h}.
$$

At $h=1$ take the limit $a\uparrow1$. By homogeneity, $|F(v)|\le(3M/2)\|v\|^2\sqrt{(Dv,v)}$ for arbitrary $v\in V$.

Fix $w=u_i$. Write $d=d_i$, $z=(w,v)$ and $b=(Dv,v)$ for a unit vector $v\in V$. The sum of the cubics at $w\pm\sqrt3 v$, less $2F(w)$, equals $18(w,v^2)$. Thus

$$
 |(w,v^2)|\le \frac{M}{6}
 \left(\sqrt d+\sum_{\pm}(2\pm\sqrt3 z)\sqrt{d+3b\pm2\sqrt3 dz}\right).
$$

The two coefficients in the sum are positive and add to four. Weighted Cauchy bounds the sum by $4\sqrt{d+3b+3dz^2}$. Using $8\sqrt{d(d+3s)}\le10d+6s$ at $s=b+dz^2$ gives

$$
 |(w,v^2)|^2\le M^2(3d/4+3b/2+3dz^2/2).
$$

Compress $L_w$ to $V$ and multiply on both sides by $P_0^{1/2}$. Its squared Hilbert–Schmidt norm is $\sum_{j,k}p_jp_k W_{ijk}$. Evaluate in an orthonormal eigenbasis of this weighted matrix. In the preceding estimate substitute $P_0^{1/2}v$ for each basis vector $v$, using homogeneity and $\|P_0^{1/2}v\|\le1$. The sums of the three terms inside parentheses are bounded respectively by $3dN/4$, $3H/2$ and $3dp_i/2$. Weight by $p_i$, sum over $i$, and use $p_i^2\le p_i$. This proves the lemma. $\square$

## 3. The lower bound uses the same products

We give the numerical certificate to make the size of the contradiction reproducible. Set $r=4/15$, $s=3/5$, $A=(1-r)^2(1-s)^2$ and

$$
 p(x)=x(x-r)^2(x-s)^2/A,\qquad
 g(x)=A p(x)(1-x)(2.27-x),\qquad p_i=p(h_i).
$$

The two double roots suppress interior energies that would otherwise dominate the sum. Write $b(x,y)$ for the scalar product of the row

$$
 (1,x+y,x^2+y^2,xy,x^3+y^3,xy(x+y),(x-y)^4,xy(x-y)^2)
$$

with $10^{-4}$ times the vector

$$
 (-5870,21347,-125370,153786,196836,-161772,-88651,-336869).
$$

**Lemma 3 (rational certificate).** On the stated charge interval, $0\le p_i\le1$,

$$
 N\ge12663,\quad \sum_i g(h_i)\le1.832,\quad H\le \frac{257625}{15367},
$$

and the following inequalities hold for $x,y\in[0,1]$ and each transverse index $i$.

$$
\begin{aligned}
 b(x,y)&\le p(x)p(y)+180(g(x)+g(y)),\\
 \sum_{j,k} W_{ijk} b(h_j,h_k)&\ge108.5-500d_i,\\
 \sum_{j,k} W_{ijk}p_j&\le942.
\end{aligned}
$$

*Proof.* For $N$ use the first five moments of $L_e$ on $V$. For $\sum_i g(h_i)$ replace $2.27$ by the larger $5/2+7c/24-26/15$. The two highest coefficients after the shift $x\mapsto x+c/12$ are then precisely those of the [seventh relation](../Tests/Traces/Seventh.md), so the unknown sixth moment cancels. The estimate for $H$ follows from $g(h_i)\ge1.27A p_i d_i$.

For the first six entries of the row use the [mixed row calculation](../AxisMoments/mixed_maximum.py). We recall the two remaining trace identities. In a full orthonormal energy basis write $Y=L_{u_i}$, $h=h_i$, $R=h(2-h)$, $t=c/12$. Then

$$
\begin{aligned}
 \sum_{j,k}Y_{jk}^2(h_j-h_k)^4&=R(72+108R),\\
 \sum_{j,k}Y_{jk}^2 h_jh_k(h_j-h_k)^2
 &=R(8-40h+36h^2+168t+72th+288t^2).
\end{aligned}
$$

For their derivation, put $Z=[L_e,Y]$ and project $[L_e,[L_e,Z]]$ and $L_e Z L_e$ onto the span of commutators of multiplication operators. Their pairings with $Z$ give the two sums. The [operator calculation, §§1–3](../Calculations/GlobalSeven.md) proves the two projection identities by a six-by-six Gram matrix of polynomial maps. The [independent derivation](../Calculations/SixthAudit.md) checks the metric corrections. In passing to $V$, subtract the two contributions $4h^2\phi(2,h)/c$ and $4(2-h)^2\phi(0,h)/(24-c)$ for each of the last two row functions $\phi$.

It remains to check polynomial signs. For the marginal use $p(x)\le .003+x(20x-7)^2/169$. Clear the positive denominator $c(24-c)$ in the row tests. Rescale each interval to $[0,1]$ and convert the polynomials to the Bernstein basis. Its basis functions are nonnegative and sum to one. Subdivide at midpoints when the coefficients have mixed signs. The [pointwise checker](../Calculations/maximum_gap.py) and [interval refinement](../Calculations/maximum_refinement.py) use rational arithmetic throughout. The degrees and coefficient bounds appear in [the certificate, §§4 and 6](../Calculations/SixthAudit.md). $\square$

*Proof of Theorem 1.* Multiply the lower bound for $\sum_{j,k} W_{ijk} b(h_j,h_k)$ in Lemma 3 by $p_i$ and sum over $i$. Apply the pointwise upper bound for $b$ to the same sum. For the term involving $g(h_j)$ permute the indices to fix $j$ and apply the marginal estimate. Do the same at $k$. This is where the symmetry of the **same array** is used. With $H_0=257625/15367$ we obtain

$$
 \frac TN\ge108.5-\frac{500H_0+360\cdot942\cdot1.832}{12663}>58.776.
$$

Lemma 2 and $M^2=8/c$ instead give

$$
 \frac TN\le\frac8{5.178}\left(\frac94+\frac3{2\cdot12663}\right)H_0<58.282 .
$$

This contradiction proves the theorem. $\square$

## 4. What remains

The bound on $c$ improves $5.2$ to $5.178$. A charge-half axis would have $c=1/2$. The calculation supplies no extrapolation to that endpoint. Its reusable feature is the inequality of Lemma 2 for **arbitrary** weights. A further test could use several choices of weights acting on the same array $W$.

## References and verification

1. [Primary trace identities](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) and [the repeated fifth trace](../Reconstruction/Foundations.md).
2. [The seventh trace and a lower bound from the table alone](../Tests/Traces/Seventh.md).
3. [Mixed sixth-degree identities](../Calculations/GlobalSeven.md), [exact contractions](../Calculations/global_sixth.py) and [independent check](../Calculations/SixthAudit.md).
4. [The original global comparison](../Calculations/MaximumGap.md). Its shorter interval yields the weaker bound $5.18$. The refinement above keeps the diagonal in the Hilbert–Schmidt estimate.
