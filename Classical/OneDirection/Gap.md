# A quantitative gap above charge one half

**Classical proof proposal for independent review · 14 December 2026**

Work under the real, positive, four-trace assumptions of [the one-direction test](README.md). No vertex algebra or pre-existing symmetry is assumed. Write $`e^2=2e`$, $`c=2(e,e)`$. The [preliminary lemmas](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Reconstruction/Foundations.md) give $`c\ge1/2`$ for nonzero $`e`$. We propose the following explicit exclusion.

```math
\boxed{\quad 1/2\le c\le 1/2+10^{-9}\quad\Longrightarrow\quad c=1/2 .\quad}
```

The width is conservative. It is useful because it gives a positive tolerance for a test for the first rotation. A search need only cross a strict numerical threshold. It remains open whether every table crosses it.

**Idea.** At charge one half there are three transverse eigenvalues. Near equality, round each eigenvalue to its nearest allowed value and try negating the middle group. The central calculation bounds the total squared error of that sign. We use an earlier rigidity estimate to get an exact sign close by. Its dimension identifies an axis. The last step shows that the original stress was this axis all along.

This proof depends on the earlier proposed [symmetry correction](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/FirstOrbit.md) and [sign rank theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/SignRank.md). The rational arithmetic is in [spectral_gap.py](spectral_gap.py). The script checks inequalities for the coefficients. Human review of the accompanying arguments is still needed.

## 1. Locate three groups of eigenvalues

Let $`P=\omega^\perp`$, $`x=e-c\omega/24`$, $`u=(x,x)=c(24-c)/48`$, $`t=c/12`$, $`a=2-2t`$. Use $`*`$ for the product projected to $`P`$, $`F_y z=y*z`$ there, and $`X=F_x`$. Then $`Xx=ax`$. On $`P\cap x^\perp`$ use the scaled eigenvalues $`s_i`$ of $`16(X+tI)`$ in an orthonormal eigenbasis $`z_i`$. They are nonnegative by the exterior inequality. The repeated fifth identity from the four laws gives

```math
D(s)=s(s-1)^2(s-8)^2,\qquad
 \sum_i D(s_i)=1024(2c-1)(17298+4053c+6946c^2-432c^3+224c^4)<0.044 .
```

Write $`s_i=b_i+d_i`$ with $`b_i`$ the nearest of $`0,1,8`$. Then

```math
|d_i|<0.04,\qquad
 \sum_{b_i=0}d_i<0.0008,\qquad
 \sum_i d_i^2<0.0011.                                             \tag{1}
```

Indeed $`D`$ exceeds $`0.044`$ outside these intervals. Between consecutive roots the logarithmic derivative is strictly decreasing, so the minimum on a closed intervening interval is at an endpoint. Above 8 the polynomial increases. In the zero interval $`D(s)\ge55s`$ and in all three intervals $`D(s)\ge40(s-b)^2`$.

Let $`R`$ be the projector on the $`1`$ group, extended by zero on $`x`$. It has rank exactly $`96\,256`$. To count, set

```math
P_1(s)=s(s-1)(s-8)^2/49,\quad P_8(s)=s(s-8)(s-1)^2/392,\quad
 W(s)=s(s-8)^2/49-5P_1(s)/7.
```

At the three centers $`W`$ is the indicator of 1, with derivative zero at 1 and 8. On the three intervals the error is at most $`3d`$ at zero and $`2d^2`$ elsewhere. The first four moments give $`|\sum_i W(s_i)-96256|\lt 0.001`$. Equation (1) and integrality prove the count.

## 2. Measure the error of the trial sign

Let $`f_{ijk}=(z_i*z_j,z_k)`$. The sign $`I-2R`$ fixes $`x`$. Every triple involving $`x`$ with an odd number of negative slots vanishes by the eigenbasis choice. It remains to bound the sum $`M`$ of $`f_{ijk}^2`$ over ordered triples with an odd number of labels 1.

Here is a polynomial way to count those entries. Use $`p=y+z`$ and define

```math
\begin{aligned}
 C_0(s,y,z)&=8(y-z)^2,\\
 C_1(s,y,z)&=-(p-1)(p-9)+(s-1)\{19(p-1)/2-8\},\\
 C_8(s,y,z)&=10(p-8)(p-2)+(s-8)\{16-38(p-2)/3\}.
\end{aligned}
```

For each triple take the cyclic sum $`\Phi=\sum_{\mathrm{cyc}}C_{b_i}(s_i,s_j,s_k)`$. At the centers its values are

| Labels | 000 | 001 | 008 | 011 | 018 | 088 | 111 | 118 | 188 | 888 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Value | 0 | 7 | 1184 | 0 | 469 | 0 | 21 | 0 | 35 | 3360 |

The polynomials were chosen to vanish on the allowed products at charge one half. The terms proportional to $`s-1`$ and $`s-8`$ cancel the first-order error there. On the four zero triples the only surviving linear terms are $`16d_0`$ on 011 and $`120d_0`$ on 088, where $`d_0\ge0`$ denotes the deviation at the zero slot. On the other triples the constant plus linear part is at least 6. For 001 it is $`7-6d_i-6d_j+29d_k/2`$ where the first two deviations are at most $`0.0008`$ each.

In each summand the homogeneous quadratic part is bounded below by $`-2(d_j^2+d_k^2)-(19/3)(2d_i^2+d_j^2+d_k^2)`$ by twice the product inequality. Thus

```math
\Phi\ge6\,\mathbf 1_{\mathrm{odd}}-30(d_i^2+d_j^2+d_k^2).
```

The primary slice norm squared is $`m=13858/3`$. Multiplying by $`f_{ijk}^2`$ and summing gives

```math
6M\le 3\sum_i F_{b_i}(c,s_i)/u+90m\sum_i d_i^2,                   \tag{2}
```

where $`F_b(c,s_i)=u\sum_{jk}C_b(s_i,s_j,s_k)f_{ijk}^2`$. The scalar polynomials $`F_b`$ in this section have two arguments, distinguishing them from the multiplication operators.

## 3. Why the first-order errors do not accumulate

The two-variable polynomials in (2) are explicitly computable. Fix $`s=s_i`$, $`v=s/16-t`$, $`Y=F_{z_i}`$. In order, the traces of $`Y^2,XY^2,X^2Y^2,XYXY`$ on $`P`$ are

```math
m,\qquad n=899v,\qquad S=(496av+148v^2)/3+965u/9,\qquad
 J=992v^2/3-116av+40u/3 .
```

In $`C_b`$ make the linear substitutions

```math
1\mapsto m,\quad p\mapsto32(n+tm),\quad p^2\mapsto512(S+J+4tn+2t^2m),
 \quad(y-z)^2\mapsto512(S-J).
```

Multiply the result by $`u`$ and subtract $`2v^2 C_b(s,16(a+t),s)`$ for the two ordered entries involving $`x/\sqrt u`$. This is $`F_b(c,s)`$, since $`Yx=v z_i`$.

At $`c_0=1/2`$ each $`F_b(c_0,b)=0`$. Its derivative in $`s`$ can cause terms linear in the deviations. Subtract a common polynomial

```math
B(s)=\partial_sF_1(c_0,1)P_1(s)+\partial_s F_8(c_0,8)P_8(s).
```

It vanishes at the three centers and has the two required derivatives. The short moments control its sum. For clarity, here are sufficient bounds with slack, verified by rational polynomial expansion in spectral_gap.py.

```math
\begin{aligned}
 |\textstyle\sum_i B(s_i)|&<0.32,\\
 |F_b(c,b+d)-F_b(c_0,b+d)|&\le30000(c-c_0),\\
 |F_b(c_0,b+d)-B(b+d)|&\le33000\,\mathbf1_{b=0}d+5100 d^2 .
\end{aligned}
```

To reproduce the bounds, use the primary power sums of $`X`$ of degrees zero through four,

```math
196883,\quad 0,\quad mu,\quad 899au,\quad
 (644/3)a^2u+(2050/9)u^2 .
```

Replace $`X`$ by $`16(X+tI)`$ and subtract its eigenline at $`16(a+t)`$. Expand in $`c-c_0`$ and $`d`$, bounding each nonconstant term by the absolute coefficient times the appropriate powers of $`10^{-9}`$ and $`0.04`$. Equations (1) and these estimates give

```math
\sum_i F_{b_i}(c,s_i)
 <0.32+196882\cdot30000\cdot10^{-9}+33000\cdot0.0008+5100\cdot0.0011<39.
```

As $`u\gt 0.24`$, (2) gives $`M\lt 160`$.

## 4. Return to an exact axis

By the [tetrahedron estimate and correction argument](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/FirstOrbit.md), an involution with ordered odd sum less than $`62868/131`$ can be corrected within its orthogonal conjugacy class to an exact symmetry at Frobenius path distance less than $`0.625`$. Write $`R'`$ for the negative projector of this symmetry. Thus $`\|R'-R\|_{\mathrm{F}}\lt 0.313`$. By the [rank theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/SignRank.md), an exact sign of rank $`r=96256`$ is an Ising sign. Let $`a_*`$ be its charge-half axis, $`x_*=a_*-\omega/48`$. The [axis contraction](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/ThirdSolution.md) gives

```math
(x_*,x)=\frac{564}{48r}\operatorname{tr}(R' X).
```

On the range of $`R`$ the eigenvalues of $`X`$ are at least $`0.96/16-t`$. Also $`\|X\|_{\mathrm{F}}=\sqrt{mu}\lt 34`$. Hence

```math
(x_*,x)\ge \frac{564}{48}\left(0.96/16-t-0.313\cdot34/r\right)>0.214 .
```

Consequently $`(a_*,e)=(x_*,x)+c/96\gt 0.219`$, and $`\|a_*-e\|\lt 1/4`$.

Finally for $`d=e-a_*`$ the stress equation gives $`2(I-L_{a_*})d=d^2`$. The spectrum $`2,0,1/2,1/16`$ bounds the left side below in norm by $`\|d\|`$. The right side has norm at most $`4\|d\|^2`$ by the cubic bound and Norton. For the latter inequality maximize $`\|z^2\|=N`$ over unit vectors. Stationarity gives $`z(z^2)=N^2z`$. For $`w=z^2/N`$ one has $`N^2=\|zw\|^2\le(z^2,w^2)=Nf(w)\le4N`$. Thus $`d=0`$ and the gap follows.
