# How much can random splittings tell us about the best sign?

**Classical argument for human review · 12 December 2026.** AI-generated research. [Exact arithmetic](random_signs.py) · [The previous orbit estimate](../Notes/FirstOrbit.md)

**A failed approach.** A [sufficient test](ApproximateSign.md) asks for one splitting of a real multiplication table into positive and negative directions with very little error. Could we show one exists from the averages of high powers of its score? The first **eight billion** such averages under a uniformly random splitting are compatible with every score missing the target. Even the known example has this limitation.

Let $f$ be the real primary cubic, $d=196883$, $A=13858/3$ and $N=\|f\|^2=dA$. Let $s$ range over orthogonal involutions with negative dimension **98,304 or 96,256**, choosing one of the two dimensions throughout. Write $\mu$ for uniform probability on this Grassmannian and

$$
q(s)=\langle f,s^{\otimes3}f\rangle/N .
$$

A sign preserving the table has $q=1$. The ordered sum of squared entries violating the sign equals $N(1-q)/2$.

**Obstruction.** For each row below there exists a finite positive probability distribution on actual splittings which integrates **every polynomial in the entries of $s$** up to degree $D$ exactly as $\mu$ does, while satisfying the bound in the second column at every point of its support.

| $D$ | $\lvert q\rvert$ at most |
|---:|---:|
| $10^8$ | $1/2$ |
| $10^9$ | $9/10$ |
| $10^{10}$ | $999/1000$ |
| $24\cdot10^9$ | $2499/2500$ |
| $10^{11}$ | $1-3/2000000$ |

In the fourth row the sum of squares of entries violating the sign is always above **181,893**, well above the sufficient threshold 138,580. The final row still excludes the [earlier tolerance](../Notes/FirstOrbit.md) of $62868/131$. All rows apply even to the actual Monster table. In particular the first $\lfloor D/3\rfloor$ scalar moments of the overlap admit such a distribution. The same applies simultaneously to entries of the gradient, Hessian and their products within the degree budget, since differentiation by a fixed rotation preserves degree in $s$.

The hypotheses are the two slice traces and positivity on alternating pairs from [RankIdentity](RankIdentity.md). In its notation the symmetric slices $F_i$ have trace zero and Gram $AI$, and $K(X)=\sum_iF_iXF_i$ satisfies $K\ge-I/3$ on skew matrices. No classification enters.

## Two rotation calculations

Write $D_{ij}$ for differentiation by conjugation along $X_{ij}=E_{ij}-E_{ji}$, $i<j$. Put $\Delta=\sum D_{ij}^2$ and $\Gamma(q)=\sum (D_{ij}q)^2$. These sums are unchanged by orthogonal changes of basis. We claim

$$
 |\Delta q+\lambda q|\le \lambda a,\qquad
 \Gamma(q)\le L(1-q^2),\qquad
 \lambda=6(d+2),\quad a=1/40,\quad L=8(3A+2)/N.                \tag{1}
$$

Diagonalize $s$ with signs $\sigma_i$. Put $t=\operatorname{tr}(s)/d$, $p=\langle f,(s\otimes s\otimes I)f\rangle/N$ and $v_k=\operatorname{tr}(sF_k)$. Then

$$
 \Delta s=-2ds+2dt I,\qquad
 \Delta q=-6(d+2)q+6dtp+12t-12(v,sv)/N .
$$

Indeed $D_{ij}s=(\sigma_j-\sigma_i)(E_{ij}+E_{ji})$. The six cross terms of the product rule are each, before division by $N$,

$$
 \sum_{i<j,k}2(\sigma_j-\sigma_i)^2\sigma_k
       (f_{iik}f_{jjk}+f_{ijk}^2)
 =2(tN-qN-(v,sv)).
$$

This uses the trace and slice norms. Now $|p|\le1$, $\|v\|^2\le A\|s\|^2=N$ by the slice Gram, and $dt$ is 275 or 4371. This gives the first bound.

For skew $X$ let $Y_X$ be the sum of its three slot actions and $b=s^{\otimes3}f$. Each squared slot norm on $f$ is $A\|X\|^2$, and each cross pairing is $\sum_i\operatorname{tr}(XF_iXF_i)=-(X,KX)$. Thus

$$
 \|Y_X f\|^2=3A\|X\|^2-6(X,KX)\le(3A+2)\|X\|^2 .
$$

The sign exchanges $f,b$, so differentiation of the conjugation gives $D_Xq=-2\langle Y_X f,b-qf\rangle/N$. The $X_{ij}$ are orthogonal with squared norm two. Taking the squared norm of this linear functional on skew matrices therefore gives the second bound in (1), including the factor two from this basis.

## A small exceptional set

Set $u=(q-a)_+/(1-a)$ and $h=4,500,000,000$. The constants satisfy $\lambda(1-a)/(L(1+a))\ge2h$. For $k\ge1$, integrate $(q-a)_+^{2k-1}\Delta q$ by parts. Each $D_{ij}$ is skew-adjoint under $\mu$ by invariance. On $q>a$ use $1-q^2\le(1-a^2)(1-u^2)$. This gives

$$
 2h\,\mathbb E u^{2k}\le (2k-1)\mathbb E[u^{2k-2}(1-u^2)] .
$$

For $k=1$ one can approximate the positive part by smooth functions with derivatives in $[0,1]$ vanishing below $a$. Rearranging and iterating the ratio bound $(2k-1)/(2h+2k-1)\le k/(h+k)$ gives

$$
 \mathbb E u^{2k}\le {h+k\choose k}^{-1},\qquad
 \mathbb E(1-u^2)^{1-h}\le
 \sum_{k\ge0}\frac{h(h-1)}{(h+k)(h+k-1)}=h .
$$

The second step expands a series of nonnegative terms. Applying this also to $-q$ gives, for $a<\theta<1$,

$$
 \mu\{|q|>\theta\}\le 2h\left[1-\left(\frac{40\theta-1}{39}\right)^2\right]^{h-1}.       \tag{2}
$$

## Matching all the moments

Let $W$ be the space of polynomials of degree at most $D$ restricted to the Grassmannian, $m=\dim W$. In an orthonormal basis of $W$ for $L^2(\mu)$ the sum of squared basis functions is constant by transitivity, hence equal to $m$. The kernel of orthogonal projection $\Pi$ onto $W$ is therefore bounded by $m$ by Cauchy–Schwarz.

In fact we can keep the distribution **nearly uniform everywhere outside the excluded region**. Take $B=\{|q|>\theta\}$ and put $TP=\Pi(1_B P)$ on $W$. Its norm for the sup norm is at most $\epsilon=m\mu(B)$. The estimates below give $2\epsilon<2^{-10^8}$ in every row. Thus $H=\sum_{j\ge0}T^j1$ converges uniformly and $\|H-1\|_\infty\le\epsilon/(1-\epsilon)<2^{-10^8}$. The density $1_{B^c}H$ is nonnegative and satisfies

$$
 \Pi(1_{B^c}H)=H-TH=1 .
$$

Hence all means in $W$ are exactly preserved, including total mass. To get a finite distribution, the vector of basis means belongs to the convex hull of its evaluation vectors on $B^c$, since the latter is compact and its convex hull is closed in finite dimension.

Here $m\le \binom{M+D}{M}$ with $M=d(d+1)/2<2\cdot10^{10}$. For the five rows in order, upper bounds on $m$ are $2$ raised to $10^9,6\cdot10^9,3\cdot10^{10},44\cdot10^9,8\cdot10^{10}$. For the first two use $\binom{M+D}{D}\le [3(1+M/D)]^D$. For the third and fourth sum all binomial coefficients. For the last take the term of degree $M$ in $(1+1/5)^{M+D}$ and use $5^M(6/5)^{M+D}\le[5(6/5)^6]^{2\cdot10^{10}}<16^{2\cdot10^{10}}$. The brackets in (2) are below $4/5,1/5,2^{-8},2^{-10},2^{-18}$ respectively. These bounds give $2m\mu(B)<2^{-10^8}$ in all five rows, using $(4/5)^4<1/2$. The [check](random_signs.py) uses rational arithmetic throughout.

**Where this leaves the problem.** A support argument from these truncated Haar moments and positivity alone cannot force a good splitting. Even a polynomial weighting nonnegative on the Grassmannian gives a weighted mean overlap at most $\theta$ when its degree plus three is within the row's budget. The replacement measure need not be invariant or charge every open set. This gives no counterexample to existence of a symmetry, and leaves open a proof from the equations at a *global maximizer*, from a nonuniform construction, or from further structure of the table.

[Back to the investigation](README.md) · [Licenses and reuse](../../LICENSING.md)
