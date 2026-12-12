# Which equations would force a distribution of axes?

[Quadratic test](Quadratic.md) · [Counting approach](Count.md) · [Arithmetic](geometry_test.py)

**AI-generated classical research and review, 11 December 2026.** Two independent AI reviewers checked different parts of the [quadratic argument at 5832b31](https://github.com/MaraAlexeev/monster-route-lean/blob/5832b3168f64d60eec115d1e9f668cb79f518e35/Classical/AxisMoments/Quadratic.md). They found no gap in the conditional deduction. Neither review establishes the missing hypothesis or substitutes for human review.

For a candidate with a compact real form, the centered axes are a finite set of real points. We want the trace of every homogeneous quadratic vanishing on those points to be zero. The issue is how to deduce **all** such vanishing relations from the multiplication table. We give an explicit system of degree at most three and a precise limit on the available calculation.

## 1. What survived review

**Counting.** The delicate common-neighbor bound uses the same charge-$4/5$ vector $h$ for all neighbors $z$ of a 3A pair $a,b$. Here is a second check. With $c=\tau_a b$ and $[x,y]=1024(x,y)$, [Lam and Yamauchi, Theorems 2.9 and 2.11](https://arxiv.org/pdf/1604.04989#page=11) give

```math
h=\frac{64}{135}(2a+2b+c-16ab).
```

Here $ab=a_{(1)}b$. The sign of $z$ commutes with both signs and is nontrivial. Thus $\tau_{a\circ z}\tau_b$ has order six, so $[a\circ z,b]=5$. Expanding $a\circ z=a+z-4az$ gives $5=13+32-4[ab,z]$. Since $[c,z]=32$, substitution gives $[h,z]=0$. For the conjugacy used in the crossing count, [Sakuma, Lemma 4.1 and Theorems 4.3–4.4](https://arxiv.org/pdf/math/0608709#page=12) suffice. Two disjoint sign orbits of equal size would have even total size, ruling them out in the odd cases.

**Algebraic geometry.** The [complex axis ideal](Quadratic.md#an-algebraic-way-to-attack-the-open-condition) uses the bilinear extension of the metric. The full fusion rules allow the application of the two-axis theorem to $e,\bar e$. The square equation has injective differential into the full weight-two space. [Nakayama’s lemma](https://stacks.math.columbia.edu/tag/00DV) and the [Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV) then give the reduced algebra of functions on the real points, allowing the empty set. Denote the ideal by $J$.

The trace test applies to homogeneous quadratics. For an arbitrary polynomial $(Bx,x)+(u,x)+c$ of degree at most two, the corresponding trace is $\operatorname{tr} B+dc/n$, where $d=196883$ and $n=47/192$. Indeed $(u,x)$ agrees on all solutions with $(12/23)(F_u x,x)$ and $\operatorname{tr}F_u=0$. Replace $c$ by $(c/n)(x,x)$.

## 2. A cubic presentation of the axis ideal

Use $e=x+\omega/48$ with $x$ primary. Retain $(e,e)=1/4$ and $ee=2e$. On full weight two write $C(u,v,w)=(uv,w)$ and $M=16L_e$. A subscript on $M$ denotes precomposition on the indicated slot. For indeterminates $a,b,c$ put $s=a+b+c$, $p=ab+bc+ca$ and

```math
W(a,b,c)=(17s-212)(s^2-4p)+168abc.
```

In place of the spectral and fusion projectors, impose the following identity on triples of basis vectors,

```math
[W(M_1,M_2,M_3)C](u,v,w)
=384\sum_{\rm cyc}(e,u)\,(M(216I+M)v,w). \tag{1}
```

**Recover the spectrum.** Insert $u=\omega$. We have $Me=32e$, $M(\omega-e)=0$ and $W(0,t,t)=0$. Hence the left side represents $W(32,M,M)M/16$ on the remaining slots. The right side represents $96M(216I+M)+384\cdot2\cdot248\cdot32\,ee^t$. Since $W(32,t,t)=32(10624-240t+32t^2)$, this yields

```math
M(M-I)(M-8I)=95232\,ee^t.
```

Multiplication by $M-32I$ gives a squarefree annihilator. The 32-eigenprojector is $4ee^t$.

**Recover the fusion rules.** The eigenspaces are mutually orthogonal and nondegenerate for the bilinear form. Among unordered triples from $\{0,1,8\}$ the polynomial $W$ vanishes exactly on

```math
(0,0,0),\quad(0,1,1),\quad(0,8,8),\quad(1,1,8).
```

The right side of (1) vanishes there and on every other triple from those labels. Thus (1) kills just the forbidden trilinear entries, in accordance with the [Monster fusion law](https://arxiv.org/pdf/2101.10315#page=17). Here 1 labels the $1/32$ sector of the halved product and 8 labels $1/4$. With a 32 slot take $u=e$. Different remaining eigenvalues give zero on both sides. For equal eigenvalues $t=0,1,8$, check $W(32,t,t)t/16=96t(216+t)$. For $t=32$ the right side is tripled. This proves the converse too.

The new equations have the same points as the original ones. The same square differential makes both ideals reduced. They therefore generate the same ideal $J$.

## 3. What the finite calculation covers

Assume the [closed-diagram comparison through 32 vertices](Fourth.md). The transferred averaging functional $\ell$ through degree eight annihilates (1) times **any polynomial of degree at most five**. It also annihilates the square and norm equations times any polynomial through degree six. In fact a coefficient tensor of (1) costs at most four multiplication vertices after splitting off the stress line. The moment tensor costs at most ten. Contract them, leaving the test indices free. The result vanishes in the reference by the actual axes. Its squared norm uses at most 28 vertices, so it vanishes in the candidate. This proves the assertion for arbitrary test coefficients.

Since $\ell((Bx,x))=(n/d)\operatorname{tr} B$, any trace-one homogeneous quadratic in $J$ would need a certificate using products of degree **at least nine** in this presentation. We have no general upper bound of eight. This distinction also arises in [work on moment matrices and border bases](https://arxiv.org/abs/1112.3197).

The [counting test](Count.md#3-an-algebraic-target-with-room-for-error) suggests a second attack. Let $J_4$ be all relations of degree at most four. Under the same diagram assumption, every relation obtained with products through degree four lies in the kernel of the fourth moment Gram matrix, since we may multiply by any test through degree four. A candidate without a perpendicular pair would therefore require at least $47\,622\,548\,487\,282\,416\,909$ independent additional relations modulo that kernel. A bound on the dimension lost to further cancellations could suffice even if some cancellations cannot be controlled individually.

## 4. What interpolation misses

If there is no perpendicular pair, the [quartic separators](Quadratic.md#an-algebraic-way-to-attack-the-open-condition) $D_a$ give alternative generators

```math
R_0=1-\sum_a D_a,\qquad R_{a,i}=(x_i-x_{a,i})D_a .
```

For $g\in J$ of degree $t\ge1$, telescope the coordinates to write $g(x)-g(x_a)=\sum_i(x_i-x_{a,i})g_{a,i}(x)$ with $\deg g_{a,i}\le t-1$. Hence

```math
g=gR_0+\sum_{a,i}g_{a,i}R_{a,i}.
```

Each summand has degree at most $t+4$. This gives degree six for quadratics, but these generators depend on the unknown points. In the empty case $R_0=1$, and deriving that identity from the original equations is the entire problem.

**A control with one simple real point.** Use variables $d_0,z_1,\ldots,z_m$, and write $s=\sum z_i$. Take the generators

```math
d_0^2-d_0,\quad z_i^2-z_i,\quad(1-d_0)z_i,\quad d_0(s-1/2).
```

The Boolean quotient is a product of fields, so the ideal is radical. Its only point is the origin. The constant one interpolates every value there. Nevertheless a certificate for $d_0^2$ requires total product degree at least $m+2$. Set $d_0=1$ and reduce modulo the Boolean equations. The multiplier of $d_0(s-1/2)$ must represent the reciprocal of $s-1/2$ on the cube. Its unique multilinear representative has nonzero top coefficient

```math
\sum_{j=0}^m(-1)^{m-j}\binom mj\frac1{j-1/2}
=\frac{(-1)^m m!}{\prod_{j=0}^m(j-1/2)}.
```

Multilinear reduction cannot raise degree. The multiplier thus has degree at least $m$. This example isolates the error in inferring a short certificate from a low interpolation degree. It is a polynomial example with no VOA claim.

[Check the scalar cases](geometry_test.py) · [Licenses](../../LICENSING.md)
