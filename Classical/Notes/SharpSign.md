# The sharp bound and the sign it forces

[Overview](../AllSizes.md) · [Exact arithmetic](check_ising.py) · [Comparing two tables](Saturation.md)

**13 December 2026 · Proposed classical theorem for human review.** We give a finite-dimensional derivation of the Ising spectrum and sign. Attainment of the bound is open.

## 1. Statement

Take a Euclidean space $P$ of dimension 196,883 with commutative multiplication $*$ and symmetric cubic $f(x,y,z)=(x*y,z)$. Assume the [primary mixed traces](Local-algebra-next.md#the-equations-on-the-traceless-space) through four and the nonalternating fifth. We use the fifth only with a repeated input. The [earlier sum of squares](../AxisMoments/FifthFromRanks.md) would give this fifth identity from the first four.

Adjoin a perpendicular vector $\omega$ of squared length 12. In the full algebra $B$ use

$$
\omega x=2x\quad(x\in B),\qquad xy=x*y+(x,y)\omega/6\quad(x,y\in P).
$$

Write $L_e$ for full multiplication and $F_x$ for primary multiplication. A nonzero solution $e^2=2e$ has charge $c=2(e,e)$.

**Claim.** Every such $e$ has $c\ge1/2$. Equivalently the full cubic on the unit sphere is bounded above by 4. At equality, $L_e$ has the following spectrum.

| Eigenvalue | 2 | 0 | $1/2$ | $1/16$ |
|---|---:|---:|---:|---:|
| Multiplicity | 1 | 96,256 | 4,371 | 96,256 |
| Sign | $+$ | $+$ | $+$ | $-$ |

The indicated sign preserves all products. In particular, **all one-ended primary diagrams, of every size, lie in a fixed subspace of dimension 100,627** whenever equality occurs.

The charge, spectrum and sign are classical in the vertex algebra setting. Compare [Matsuo, §4](https://arxiv.org/pdf/math/0007169#page=16) and [Miyamoto's construction](https://www.sciencedirect.com/science/article/pii/S002186939690023X). Here we use no Virasoro module classification, fusion rule or comparison with the known Moonshine table. We make no claim of priority.

## 2. Why all the energies are nonnegative

For primary parts $x,y$ of $u,v$, let $Z=xy^t-yx^t$ and $K(M)=\sum_i F_i M F_i$ in an orthonormal basis. The commutator $[L_u,L_v]$ kills $\omega$ and on $P$ equals $(K+I/3)Z$ by comparing entries, including the scalar contribution. The [fourth trace](Local-algebra-next.md#remove-the-rotations) gives possible eigenvalues $845/3,-1/3$ for $K$ on skew matrices. Thus

$$
(u^2,v^2)-(uv,uv)
 =\tfrac12\langle Z,(K+I/3)Z\rangle\ge0.
$$

Equality forces the full multiplication operators to commute. For $u=e$ and $L_e v=hv$ the left side is $h(2-h)\|v\|^2$. All energies $h$ therefore lie between zero and two. If $L_e v=0$, multiplication by $v$ preserves every eigenspace of $L_e$.

## 3. One nonnegative polynomial

Omit $e=\omega$, which has charge 24. Invariance gives $(e,\omega)=(e,e)$, so with $t=c/12$ put

$$
x=e-c\omega/24,\qquad n=(x,x)=c(24-c)/48,\qquad
 x*x=a x,\qquad a=2-2t .
$$

In particular $0<c<24$. On the complement of $e,\omega-e$ the energy operator is $X+tI$ where $X=F_x$. On the primary line through $x$ the eigenvalue of $X$ is $a$. To compute the transverse power sums, take the traces of $(X+tI)^i$ and subtract $(a+t)^i$. In order from zero to five the traces of $X^i$ are

$$
196883,\quad 0,\quad \tfrac{13858}3n,\quad 899an,\quad
\tfrac{644}3 a^2n+\tfrac{2050}9 n^2,\quad
\tfrac{175}3a^3n+\tfrac{1075}9 an^2.
$$

We want a polynomial nonnegative on every possible energy with zeros at exactly the three predicted transverse values. Zero is an endpoint, so a single factor there suffices. The two interior zeros require squares. This uses exactly five moments. Summing over transverse energies gives

$$
\begin{aligned}
 &1024\sum_h h(h-1/16)^2(h-1/2)^2\\
 &\qquad=(2c-1)(17298+4053c+6946c^2-432c^3+224c^4).
\end{aligned}
$$

The quartic is positive for $c\ge0$, since $6946-432c+224c^2$ has negative discriminant. This proves $c\ge1/2$. At equality every summand vanishes. The dimension and first two sums give 96,255 zeros, 96,256 copies of $1/16$ and 4,371 copies of $1/2$. The two removed directions add one zero and one two.

At a positive maximum $M$ of the full cubic, a maximizing unit vector $p$ satisfies $p^2=Mp$ by differentiation. The charge of $2p/M$ is $8/M^2$. Thus $M\le4$ with equality precisely when a charge-$1/2$ element exists. The corresponding primary bound is

$$
\max_{\|y\|=1,\ y\in P} f(y,y,y)
 \le \frac{23/12}{\sqrt{47/192}} .
$$

Indeed a primary maximizer has $y*y=b y$. Choose $0<c\le12$ with $b=(2-c/6)/\sqrt{c(24-c)/48}$, a strictly decreasing function covering all nonnegative values. Then $e=\sqrt{c(24-c)/48}\,y+c\omega/24$ satisfies $e^2=2e$.

## 4. The mixed products at equality

Let $Z,H,W$ be the transverse spaces at energies $0,1/2,1/16$. The primary space splits into $\mathbb{R}x,Z,H,W$. In that order the eigenvalues of $X$ are

$$
a=23/12,\qquad s=-1/24,\qquad b=11/24,\qquad r=1/48.
$$

Here $n=47/192$. To prove that $D=W^\perp\cap P$ is closed, the only triple left to exclude is $H,H,W$. Indeed multiplication by a vector in $Z$ preserves every energy by §2, and multiplication by $x$ is diagonal.

Take a unit $z\in H$ and $Y=F_z$. Using $x*z=bz$ in the mixed traces gives, for $j=0,1,2$,

$$
\begin{aligned}
 (\operatorname{tr}X^j Y^2)_j&=(13858/3,9889/24,314239/1728),\\
 (\operatorname{tr}X^j Y X Y)_j&=(9889/24,-3151/108,-11155/2304).
\end{aligned}
$$

For the last entry, each tree in the fifth trace evaluates to $a^2 b$, $ab^2$ or $b^3$ depending on how the three $x$'s are paired. The [script](check_ising.py) sums the cyclic terms explicitly.

Consequently

$$
\operatorname{tr}\big((X-sI)(X-bI)Y(X-rI)Y\big)
 =\frac{29645}{27648}
 =(a-s)(a-b)(b-r)b^2/n .
$$

In an eigenbasis the rightmost expression accounts for the entire row of $x/\sqrt n$, since $Yx=bz$. Of the remaining rows only $W$ can contribute. The columns in $Z$ do not couple to $W$, the column of $x$ is zero there, and $X-rI$ removes the $W$ columns. What remains is

$$
(r-s)(r-b)(b-r)\|\operatorname{proj}_W Y|_H\|_F^2=0 .
$$

The coefficient is nonzero, so $D$ is closed. As an extra check the trace with the two polynomials $(X-sI)(X-rI)$ and $X-sI$ is $847/432$. Subtracting the contributions with a row or column on the $x$ line leaves $(b-s)^2(b-r)\|\operatorname{proj}_H Y|_H\|_F^2=0$. This also gives $H H\subseteq\mathbb{R}e\oplus\ker L_e$ in the full table.

## 5. Why the remaining odd triples vanish

Here is a more general result. Suppose $D$ is any proper primary subalgebra and $W=D^\perp$. Suppose a unit $v\in D$ acts on $W$ by a single scalar $\alpha$. Then **negating $W$ and fixing $D$ preserves multiplication**. This applies to §4 with $v=x/\sqrt n$.

For $z\in W$ put $T=F_v-\alpha I$. The matrix $T$ kills $W$ and maps into $D$. Since $D$ is closed, $F_z$ maps $D$ into $W$. Hence $TF_zT=0$. Take the trace against $F_y$ for $y\in W$. The fourth, third and second trace formulas give

$$
0=(40/3+3152\alpha^2)(z,y)-116(v*v,z*y).
$$

Here $3152=992/3-2\cdot899+13858/3$. Since $v*v\in D$, it preserves $W$ and acts there by $\mu=10/87+(788/29)\alpha^2$.

Next take the trace against $F_y F_l$ for $y,l\in W$. In the fifth trace with cyclic order $v,z,v,y,l$ the alternating term is zero. The trees pairing the two copies of $v$ contribute $(4+4-22)\mu f(z,y,l)$. Each other tree contributes its coefficient times $\alpha^2 f(z,y,l)$. Only the metric term pairing the two copies of $v$ remains. Including the lower traces from the two subtractions gives

$$
\begin{aligned}
 0&=(10/3+542\alpha^2-14\mu) f(z,y,l)\\
  &=\frac{50+4686\alpha^2}{29} f(z,y,l).
\end{aligned}
$$

See the [five-term expansion](Saturation.md#3-a-uniqueness-test-for-slices) for the coefficients. The positive factor proves $f(W,W,W)=0$. The two possible kinds of triple with an odd number of entries in $W$ now vanish. This proves the sign assertion. Extending the sign to fix $\omega$ preserves the full table.

## 6. A test that starts with a vector and a number

Choose a nonzero $v\in P$ and a real number $\alpha$. Start with the span of $v$ and $\operatorname{im}(F_v-\alpha I)$. Close it under multiplication and linear combinations. **If the resulting space is proper, a nontrivial sign exists.** Indeed its orthogonal complement lies inside the $\alpha$-eigenspace. Apply §5 after normalizing $v$ and rescaling $\alpha$.

The [converse argument](OneMissing.md#5-a-consequence-for-arbitrary-subalgebras) shows that any success in this search already forces Ising equality.

At an Ising equality point take $v=x$, $\alpha=1/48$. The starting image is already exactly $D$ by the four distinct eigenvalues, and closure was proved in §4. Every one-ended construction uses only the metric and cubic, so the sign fixes its output. A nonzero $W$ therefore confines every output to a proper subspace.

**Open.** We have no proof that such a pair $v,\alpha$ exists in every admissible table. The algebraic implication supplies a way to check a pair. It leaves attainment and identification of the full group open. For comparison the [script](check_ising.py) also lists the five transverse power sums at charge two.
