# How many Ising axes would be enough?

[Overview](README.md) · [Quadratic test](Quadratic.md) · [Arithmetic](geometry_test.py)

**Classical research draft for review · 11 December 2026.** This is an AI-generated conditional argument. We have an upper bound in the absence of perpendicular axes. Establishing a lower bound in an arbitrary candidate remains open.

In Moonshine there are nearly $10^{20}$ special directions called Ising axes. Which of their properties do we really need to deduce Moonshine? The [quadratic test](Quadratic.md) asks whether their squared projections recover squared length. Here is a different sufficient condition. **Even a small fraction of that many distinct axes would suffice, however they are distributed.**

Let $V$ be strongly rational and holomorphic of CFT type at central charge 24 with $V_1=0$ and a compact real form. Write $B$ for the real weight-two space, $xy=x_{(1)}y$ for its product, $(\ ,\ )$ for the invariant form with vacuum norm one, and $P=\omega^\perp\subset B$. Let $X$ be the set of real Ising vectors and $N=|X|$.

**Claim.** If no two axes are perpendicular, then

```math
N\le N_0=7\,199\,743\,533\,955\,426.
```

A larger set forces a perpendicular pair and hence Moonshine by [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10). For scale, the [standard Moonshine orbit](AQuestionAboutAxes.md#1-why-degree-five-is-a-natural-stopping-point-for-interpolation) has $97\,239\,461\,142\,009\,186\,000$ elements, over 13,500 times the bound.

This also yields the desired distribution after recognition. Transport the standard orbit along the complex isomorphism. Its axes are real in the chosen compact form by [the conjugate-axis argument](Quadratic.md#an-algebraic-way-to-attack-the-open-condition). The uniform second moment on the reference primary space is scalar by [Monster irreducibility](AQuestionAboutAxes.md#2-what-is-already-computable-from-short-multiplication-diagrams). It transfers because the normalized invariant bilinear form and the conformal vector are preserved.

## 1. Two views of the neighbors of one axis

Assume there is no perpendicular pair. Use $[x,y]=1024(x,y)$. Join two axes when $[x,y]=32$, the type called 2A. Each edge belongs to exactly one triangle by [Lam and Yamauchi, Theorem 2.9 and Lemma 2.10](https://arxiv.org/pdf/1604.04989#page=11). At an axis $a$, its neighbors therefore occur in pairs

```math
x,\quad x'=a+x-4ax.
```

Between any two different pairs the four inner products, after possibly exchanging the members of one pair, form one of two arrays,

```math
\begin{pmatrix}13&5\\5&13\end{pmatrix}
\qquad\text{or}\qquad
\begin{pmatrix}4&4\\4&4\end{pmatrix}.
```

Here is why. Multiplication by $a$ has eigenvalue $1/2$ on $x-x'$ and zero on $x+x'-a/4$. Orthogonality gives equal diagonals and equal off-diagonals. There is no cross edge, by uniqueness of the triangle. The [common-neighbor calculation](Quadratic.md#2-count-common-neighbors) excludes 3C and 5A. If $x,y$ are 3A, replacing $x$ by $x'$ gives 6A by [Lam and Yamauchi, Lemma 3.2 and its proof](https://arxiv.org/pdf/1604.04989#page=14). Conversely, for a 6A pair its central axis is the unique common neighbor, here $a$. Thus $x'=\tau_y\tau_x y$ by [Theorem 2.13(3)](https://arxiv.org/pdf/1604.04989#page=12), so $x',y$ are 3A. The remaining possibility is 4B on both entries.

Let $H$ record the first array, with ones for those pairs of pairs and zeros elsewhere, including the diagonal. The **sums** $x+x'-a/4$ have Gram matrix $560I+20H$. Hence the smallest eigenvalue of $H$ is at least $-28$.

Now use the **differences** $v=(x-x')/\sqrt{448}$, of unit length in the scaled metric. They lie in the $4371$-dimensional $1/2$ eigenspace by [the trace calculation](Pair.md#2-a-positive-average-forces-that-row). For different pairs the inner products of the differences are $0$ or $\pm1/28$. Thus the Gram matrix of the symmetric tensors $v\otimes v$ satisfies

```math
I+H/784\succeq (27/28)I.
```

These tensors are linearly independent. There are at most $4371\cdot4372/2$ pairs, and each axis has at most $k=19\,110\,012$ neighbors.

## 2. From the local bound to the total count

Let $C$ be the adjacency matrix on all axes. With $p=[a,y]$ and $r=[y,\tau_a y]$, the [cubic test](Pair.md#1-the-polynomial) gives the matrix identity

```math
\left(\frac{(p-4)(r+3-(p-9)^2)}{8}\right)_{a,y\in X}
=-945(2025I+C).
```

The identity uses the absence of types 2B and 4A. Each row is a polynomial of degree at most three in $u=y-\omega/48$. On centered axes one has $(u,u)=47/192$ and $u\ast u=(23/12)u$ for projected multiplication $\ast$. These equations let us raise the degree of any lower term to three. Replace a linear factor by the corresponding component of $(12/23)u\ast u$ and replace constants using the norm equation.

Consequently $2025I+C$ has rank at most $r_3=\binom{196883+2}{3}$. Apply Cauchy–Schwarz to its nonzero eigenvalues. The trace is $2025N$ and the sum of the squares of all entries is at most $(2025^2+k)N$. Therefore

```math
2025^2N^2\le r_3(2025^2+k)N.
```

Division and rounding down give the claim if $N>0$. The bound includes the empty set.

## 3. An algebraic target with room for error

Use the [complex axis ideal $J$](Quadratic.md#an-algebraic-way-to-attack-the-open-condition) with its full fusion equations. Its coordinate ring is precisely the space of functions on $X$. Let $h_4$ be the dimension of the image in that ring of all polynomials of degree at most four. Then $h_4\le N$, with equality in the absence of perpendicular axes by the quartic separator. It would suffice to prove

```math
h_4>N_0.
```

This gives a quantitative test for the [fourth-order comparison](Fourth.md). Conditional on that comparison, let $M_4$ denote the Gram matrix of formal averages on polynomials through degree four. Its rank is $R=47\,629\,748\,230\,816\,372\,335$. Put $E=(\ker M_4)^\perp$ in any positive coefficient metric. If a counterexample exists, restriction to actual solutions must kill at least

```math
R-N_0=47\,622\,548\,487\,282\,416\,909
```

dimensions of $E$. Indeed the image has dimension at most $N_0$. Conversely, proving that even **one part in 6,600** of $E$ remains independent after restriction would suffice.

This is the main open comparison. The formal rank alone gives no such lower bound. The [ideal calculation](Certificates.md) explains how high-degree cancellations can erase information from low degrees.

## 4. An alternative that counts real roots directly

There is a way to express $N$ using only the multiplication and the unit ball $U$ in $B$. For

```math
H(x)=x-\frac9{35}x^2
```

the [Brouwer degree](https://www.ux1.eiu.edu/~cidelman/Classes/4855%20and%205220/Supplementary%20Texts/MilnorTopDiffVpt.pdf#page=39) satisfies

```math
\deg(H,U,0)=1-N.
```

In fact, write $F(u)=(u^2,u)/4$ on the unit sphere. At a critical point with value $\beta>0$, invariance gives $u^2=4\beta u$. Thus $a=u/(2\beta)$ has $a^2=2a$ and generates a real Virasoro algebra of central charge $1/(2\beta^2)$. By the [unitary Virasoro classification](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf), either $\beta=1$ and $u=2a$ for an Ising vector, or $\beta\le\sqrt{5/7}$.

At a nonzero zero $x$ of $H$ in the closed ball, $u=x/\|x\|$ is such a critical point with $\beta=35/(36\|x\|)\ge35/36$. Only $\beta=1$ is possible. Thus the nonzero roots are exactly $(35/36)2a$ for real Ising vectors $a$. None lies on the boundary. The derivative at each is $I-L_a$, where $L_a$ is multiplication by $a$. Its eigenvalues are negative on the axis line and positive on all other eigenspaces, so every axis contributes $-1$. The origin contributes $+1$.

A [sharp boundary estimate and polynomial approximation](RealDegree.md) show that the degree is stable for target vectors of length less than $1/35$ and can be recovered by rounding a single polynomial in the multiplication. The polynomial has very high degree.

This converts the unresolved lower bound on $N$ into a question about one continuous map on a sphere. A deformation to the Moonshine multiplication that keeps $H$ nonzero on the boundary would do it. We do not know such a deformation.

For comparison, the generic complex idempotent count of [Krasnov and Tkachev, §§3–4](https://arxiv.org/pdf/1801.00617#page=9) cannot be applied directly. Already inside Moonshine the Leech oscillator subalgebra contains symmetric matrices with product proportional to the symmetrized matrix product. Rank-one real projections give continuous families of rescaled idempotents. Over the complex numbers $vv^t$ squares to zero for nonzero $v$ with $v^tv=0$, producing solutions at infinity.

An [independent moment approach](MomentBound.md) gives a different sufficient condition by estimating the volume near each Ising maximum of the primary cubic. It still requires a lower bound for a very high moment.\n\n[Arithmetic checks](geometry_test.py) · [Licenses](../../LICENSING.md)
