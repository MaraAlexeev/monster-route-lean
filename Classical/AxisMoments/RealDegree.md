# Counting axes without choosing an axis

[Counting bound](Count.md) · [Exact scalar checks](geometry_test.py)

**Classical argument for review.** The [real degree formula](Count.md#4-an-alternative-that-counts-real-roots-directly) gives $\deg(H,U,0)=1-N$ in the open unit ball of the full real weight-two space. Here $H(x)=x-9x^2/35$ and $N$ counts real Ising axes. We give a sharp stability estimate and a finite polynomial test. Neither supplies the missing lower bound on $N$.

## 1. The separation on the boundary is sharp

For every unit $x$,

```math
\|35H(x)\|\ge1,
```

with equality precisely when $x=2a$ for an Ising axis $a$.

Put $q(x)=(x^2,x)$. By [unitarity and the critical-value calculation](Count.md#4-an-alternative-that-counts-real-roots-directly), $|q|\le4$ on the sphere and every positive stationary value above $\sqrt{80/7}$ is four. Call the corresponding maxima $v=2a$.

Every unit $x$ with $q(x)\ge34/9$ belongs to a cap

```math
x=pv+hz,\qquad z\perp v,\quad\|z\|=1,\quad 0\le h<2/5,\quad p=\sqrt{1-h^2}.
```

Indeed, on the boundary of each cap, $\lambda=(vz,z)\in[0,1]$ by the [Ising spectrum](https://arxiv.org/pdf/math/0608709#page=4), and

```math
q(x)=4p^3+3ph^2\lambda+h^3 q(z)
\le(96\sqrt{21}+32)/125<34/9 .
```

A maximum of height at least $34/9$ outside all the open caps would therefore occur in their complement's interior. It would be stationary and hence itself one of the maxima defining the caps.

For $q(x)<34/9$ we have $35(H(x),x)>1$. In a cap use the two components of $35H(x)$ along $v,z$,

```math
\begin{aligned}
V&=35p-36p^2-9h^2\lambda\le-1+37h^2/2,\\
Z&=h(35-18p\lambda-9h q(z))\ge h(17-36h).
\end{aligned}
```

For $1/5\le h\le2/5$, concavity gives $Z\ge26/25$. For $h\le1/5$, $(V+1)^2\ge0$ gives $V^2\ge1-37h^2$, while $Z^2\ge(49/5)^2h^2$. Thus equality requires $h=0$, and each $v$ gives equality.

This is also a quantitative target. A path of multiplications keeping the boundary image away from zero preserves the count at the endpoints if both endpoints satisfy the VOA hypotheses. For example, a perturbation of the square map by less than $1/9$ uniformly on the unit sphere preserves the degree along the straight segment. We have no such path for an arbitrary candidate.

## 2. A single polynomial determines the count after rounding

This bound is intended to make finiteness explicit. Its degree is too high for the current diagram comparisons. Let $D=196884$, $m=D/2$ and put

```math
z=35^2\|H(x)\|^2,\qquad J(x)=(x,\operatorname{adj}(DH(x))H(x)).
```

On the sphere $1\le z\le5041$. For the upper bound we use $\|x^2\|\le4$. To see this, maximize $(u,v^2)$ on unit pairs, choosing a maximizer with largest $(u,v)$. Call the maximum $M>0$. The self-adjoint operator $L_v$ has norm at most $M$ by the Rayleigh bound and symmetry. Since $L_vv=Mu$, equality implies $L_vu=Mv$. We may take $(u,v)\ge0$ by changing the sign of $v$. Unless $u=v$, the pair $v,(u+v)/\|u+v\|$ attains the same maximum with larger inner product. Thus $M=\max q\le4$.

By the [degree integral](https://math.stanford.edu/~eliash/Public/52h-2011/52htext.pdf#page=158), $1-N$ is the normalized sphere average of $35^D J(x) z^{-m}$. Indeed the oriented determinant of $H(x)$ followed by the images under $DH$ of an oriented tangent frame is $J(x)$. Normalizing the output divides by $\|H(x)\|^D$.

The average absolute Jacobian of the normalized map is at most $2^D$. For a regular target direction $y$ impose the sphere equation and the $D-1$ quadratic equations setting the components of $H(x)$ perpendicular to $y$ equal to zero. Each preimage in that direction is a nonsingular isolated complex solution. [Bézout’s bound on isolated solutions](https://homepages.math.uic.edu/~jan/mcs563/mcs563notes/lec01.html) and change of variables on regular sheets give the estimate.

For the Chebyshev polynomial $T_{90}$ define

```math
r(z)=\frac{T_{90}((2521-z)/2520)}{T_{90}(2521/2520)},\qquad
P(z)=\left(\frac{1-r(z)}z\right)^m
 \sum_{j=0}^{2m-1}\binom{m+j-1}{j}r(z)^j .
```

Since $r(0)=1$, the quotient is polynomial. The denominator defining $r$ exceeds six since $2521/2520=\cosh(\log(36/35))$ and $(36/35)^{90}>12$. Thus $|r|<1/6$ on the interval. In the negative binomial series the ratio of successive absolute terms in the tail from $2m$ is at most $1/4$. Also $\binom{3m}{2m}\le(27/4)^m$ by expanding $(1+2)^{3m}$. Hence

```math
|1-z^m P(z)|\le(7/6)^m\frac43\binom{3m-1}{2m}6^{-2m}
\le\frac43(7/32)^m .
```

Let $I$ be the normalized sphere average of $35^D J(x)P(z)$. Multiplication by the absolute Jacobian bound gives $|I-(1-N)|\le(4/3)(7/8)^m<1/2$. In particular $N$ is one minus the nearest integer to $I$.

The adjugate expression costs at most $D$ multiplication tensors. The degree of $P$ is at most $269m-90$, and $z$ costs two tensors. Thus $I$ has degree at most $270D-180=53\,158\,500$ in the multiplication tensor. The ordinary sphere moment formula expands this invariant as a sum of complete pairings. The [counting bound](Count.md) would follow in the desired direction from the single inequality $I<1/2-N_0$. We have not proved this inequality for an arbitrary candidate.

## 3. A control for an attempted lower bound

It is tempting to argue that the trace formulas already force the positive maximum of the cubic to be an Ising axis. Here is a test of that idea. Suppose $e^2=2e$ has charge two. On the complement of $e,\omega-e$, the [first five trace formulas](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) prescribe the power sums of multiplication by $e$, starting with power zero,

```math
196882,\quad32812,\quad9700,\quad4396,\quad2500,\quad1612 .
```

To obtain them, set $x=e-\omega/12$, so $(x,x)=11/12$ and $x\ast x=(5/3)x$. Shift the primary slice by $I/6$ and remove the line with shifted eigenvalue $11/6$. The following integer multiplicities at the nine energies $j/9$, $0\le j\le8$, satisfy all six sums,

```math
12762,\ 141701,\ 14441,\ 965,\ 19637,\ 4175,\ 1067,\ 1067,\ 1067 .
```

All nine energies are below one. The complementary stress has energy zero as well. Thus the spectral data meet even the strict transverse second derivative test for a maximum of the full cubic on the sphere. This example supplies only numbers. It gives no algebra realizing them. It shows why the single-direction traces and that derivative test alone cannot exclude a different local maximum.

[Licenses](../../LICENSING.md)
