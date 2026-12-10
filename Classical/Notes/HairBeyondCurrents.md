# Can thermal equality force an involution even without currents?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private proposal.** See the [initial review](HairBeyondReview.md) for the pointwise rank inequalities and the detailed division argument. A [separate check of the modular and analytic inputs](HairZhuReview.md) includes the exact anomaly and the positive commutator polynomial. Both checks are by models. The missing-current result in [the separate audit](HairHalfAudit.md) is independent of this argument. Here I propose a proof in the unitary holomorphic case with no condition at weight one. The delicate points are the two ordered limits, division by $`\sqrt t`$ and the cancellation in §5. This is a mathematical draft with no formal verification.

## Proposed theorem

Let $`V`$ be unitary, strongly rational, holomorphic and of CFT type. Let $`U`$ be a proper PCT-stable conformal vertex subalgebra. Use $`q=e^{-2\pi t}`$ and $`\chi_E=\operatorname{Tr}_E q^{L_0}`$. Then

```math
\limsup_{t\downarrow0}\chi_U/\chi_V\le\tfrac12 .
```

At equality the orthogonal reflection $`J`$ fixing $`U`$ pointwise and negating $`W=U^\perp`$ is an actual VOA automorphism. Thus $`U=V^J`$. No regularity of $`U`$ enters.

Modes of $`U`$ preserve both summands by adjunction. Skew symmetry gives $`w_m U\subset W`$ for every $`w\in W`$. The orthogonal splitting works for the invariant bilinear form $`B`$ as well. The two projections commute with all Virasoro modes and PCT.

The idea is to use modes whose energy shifts are small multiples of $`1/t`$. After normalization they have scalar commutators to leading order in thermal measure. To read actual products one needs the next order, $`\sqrt t`$. A cyclic sum of three equations cancels the unknown correction at this order.

## 1. Thermal estimates for fixed fields

Write $`\langle T\rangle=\operatorname{Tr}_V(q^{L_0}T)/\chi_V`$ and $`\|T\|_2^2=\langle T^*T\rangle`$. For every ordinary homogeneous state $`a`$ of weight $`h`$ there is a scalar $`\lambda(a)`$ with

```math
\big\|t^h o(a)-\lambda(a)I\big\|_2=O(\sqrt t).
\tag{1}
```

Here $`\lambda(\mathbf1)=1`$ and $`\lambda`$ vanishes on $`W`$.

For details use [Zhu's modularity and two-zero-mode recursion](https://doi.org/10.1090/S0894-0347-96-00182-8) in the exponential convention. For square-bracket weights $`r,s`$ and ordinary vacuum coordinates $`b_\emptyset,c_\emptyset`$,

```math
t^r\langle o(b)\rangle=\mathrm i^{-r}b_\emptyset+O(e^{-d/t}),
\qquad
t^{r+s}\langle o(b)o(c)\rangle
=\mathrm i^{-r-s} b_\emptyset c_\emptyset+O(t)
```

for some $`d>0`$. Indeed the normalized one-point multiplier cancels by holomorphicity. The two-mode recursion expresses the product trace by the trace of $`b[-1]c`$ and Eisenstein series multiplying traces of $`b[2m-1]c`$. Each term transforms with total weight $`r+s`$ except for the weight-two additive anomaly. Its size after scaling is $`O(t)`$, as the anomaly costs one power of $`1/t`$ against a trace of weight $`r+s-2`$. At inverse temperature the normalized product trace has the indicated vacuum limit. The same recursion gives convergence.

Square-weight decomposition of $`a`$ has weights at most $`h`$, since the new grading operator is ordinary degree plus a combination of positive Virasoro modes. Hence $`\lambda(a)`$ is $`\mathrm i^{-h}`$ times the ordinary vacuum coordinate of its top square-weight piece. All pieces stay in $`W`$ for $`a\in W`$. Finally $`o(a)^*`$ is a finite linear combination of ordinary zero modes of weights at most $`h`$, by adjunction. Applying the two estimates to the resulting finite lists gives (1), since the leading product limits factor and the adjoint mean is the conjugate.

## 2. Moving modes

Fix $`\delta>0`$ small. Put $`N=\lfloor\delta/t\rfloor`$, $`e=\sqrt t`$. An integer label $`p\ne0`$ denotes the operator

```math
A_p(a)=t^{h-1/2}a_{h-1+pN}
```

of energy shift $`-pN`$. Keep all labels fixed. First let $`t\downarrow0`$, then $`\delta\downarrow0`$. All arithmetic on labels is exact before taking limits.

For homogeneous $`a,b`$ of weights $`h,g`$ set

```math
P_{ab}(X)=\sum_{\ell\ge0}\frac{X^\ell}{\ell!}\lambda(a_\ell b),
\qquad
f_{p\ell}=t^\ell\binom{h-1+pN}{\ell}
\longrightarrow \frac{(p\delta)^\ell}{\ell!}.
```

The sums over singular products are finite. The usual commutator gives, **exactly** when $`p+q'\ne0`$,

```math
[A_p(a),A_{q'}(b)]=e\sum_{\ell\ge0}f_{p\ell} A_{p+q'}(a_\ell b).
\tag{2}
```

At opposite labels the right side instead reads $`\sum f_{p\ell}t^{h+g-1-\ell}o(a_\ell b)`$. By (1) this gives

```math
[A_p(a),A_{-p}(b)]=P_{ab}(p\delta)I+O_2(e),
\tag{3}
```

where $`O_2`$ refers to the thermal norm at fixed $`\delta`$. Rounding costs $`O(t)`$.

Each $`A_p(a)`$ is bounded in thermal second moment at fixed $`\delta`$. Indeed its adjoint is a finite sum of opposite moving modes of weights $`h-r`$ with extra factors $`t^r`$, so (3) bounds the mean commutator with the adjoint. Cycling between the two grades relates the two positive traces by the factor $`q^{pN}`$ or its inverse, bounded away from one for fixed $`\delta`$ and small $`t`$. For convergence this reasoning can first be done as a coefficient identity for each fixed nonzero integer shift. The commutator trace converges in the disk by the zero-mode formula. Dividing by the monomial factor and $`1-q^{|pN|}`$ gives convergence of the positive series. No uniform estimate in $`\delta`$ is claimed.

Choose a unit primary $`x`$ in the first nonzero weight of $`W`$, using stability under positive Virasoro modes. Choose it PCT-fixed initially and multiply by $`\mathrm i`$ if its weight is odd, so $`A_p(x)^*=A_{-p}(x)`$. The highest coefficient of $`P_{xx}`$ is nonzero, by the vacuum pairing. For all sufficiently small $`z>0`$ we have $`P_{xx}(z)>0`$. Nonnegativity follows from (3) and cycling the positive traces, with creation on the right in $`[A_p,A_{-p}]`$ for $`p>0`$. Nonvanishing follows from the polynomial. Thus for fixed $`p>0`$ and sufficiently small fixed $`\delta`$, the creation map $`A_{-p}(x)`$ has singular values bounded below by $`\sqrt{P_{xx}(p\delta)/2}`$ except on a subspace of thermal fraction tending to zero. Indeed its squared norm operator dominates the self-adjoint commutator. Apply (3), then the min-max principle in each grade.

On $`U`$ this creation map lands in $`W`$. Consequently $`\chi_W/\chi_V\ge q^{pN}(\chi_U/\chi_V-o(1))`$. Sending $`\delta`$ down to zero proves the upper bound. Henceforth follow any hot sequence attaining equality.

## 3. Calculus for the two limits

Take every inner limit from here on along the same chosen hot sequence attaining equality. Here are details to handle unbounded operators and the next-order division. For an operator $`T`$ of a single shift define

```math
M_T(R)=\frac1{\chi_V}\sum_n q^n
\#\{\text{singular values of }T|_{V_n}\text{ greater than }R\},
\qquad
m_T(R)=\limsup_{t\downarrow0}M_T(R).
```

All sums and products below have the indicated compatible shifts, each a fixed multiple of $`N`$. Use the following three conditions.

* Call a family bounded in measure here if $`\lim_{R\to\infty}m_T(R)\to0`$ as $`\delta\downarrow0`$.
* Write $`T\simeq0`$ if $`\lim_{R\downarrow0}m_T(R)\to0`$ as $`\delta\downarrow0`$.
* Write $`T\equiv0`$ if $`m_T(0)\to0`$ as $`\delta\downarrow0`$. This last condition controls the actual rank.

The limit in $`R`$ always precedes the limit in $`\delta`$. A scalar depending only on $`\delta`$, even an unbounded one, preserves all three conditions under multiplication. A scalar nonzero for arbitrarily small $`\delta`$ cannot satisfy $`\simeq0`$ times the identity. This last observation would fail if $`\delta`$ went first.

For each fixed $`\delta`$, thermal second moment bounded uniformly in small $`t`$ gives the first condition. Norm $`o_2(1)`$ gives the second. The bounded families admit finite sums and products. The relation $`\simeq`$ respects both operations among them. Indeed the min-max principle gives

```math
M_{A+B}(R+S)\le M_A(R)+M_B(S),\qquad
M_{AB}(RS)\le M_B(S)+q^{-d_B}M_A(R)
```

where $`d_B`$ is the shift of $`B`$. For the product restrict to vectors where $`B`$ has bound $`S`$ and whose images are in the subspace where $`A`$ has bound $`R`$. The shift factor stays bounded. For one negligible factor and one bounded factor first send the threshold for the negligible factor to zero, then the other to infinity. The actual-rank relation $`\equiv`$ survives arbitrary products and arbitrary rescaling, even division by $`e`$. **No such division is valid for a generic $`\simeq`$ error.**

Some elementary consequences will be used repeatedly.

1. If $`H\simeq c(\delta)I`$ for a nonzero scalar at all sufficiently small $`\delta`$, then $`H`$ has a bounded inverse up to $`\equiv`$, when source and target are the same. Cut off the singular values below $`|c|/2`$. Their weighted fraction tends to zero in the prescribed order, by comparison with $`H-cI`$. The truncated inverse has norm at most $`2/|c|`$.
2. For a shifted map $`Z:E\to F`$ between any two of $`U,W,V`$ of equal limiting thermal size, a bounded left inverse up to $`\equiv`$ is also a right inverse up to $`\equiv`$. Indeed the weighted cokernel equals the target size minus $`q^{d_Z}`$ times the weighted rank. This tends to zero in the two limits because $`q^{d_Z}\to1`$ in those limits. On the image of $`Z`$, use $`(I-ZL)Z=Z(I-LZ)`$. In particular if $`PZ\simeq cI`$ and $`P`$ is bounded in measure, compose the inverse from item 1 with $`P`$.
3. At any fixed negative label $`k`$ both $`A_k(x)`$ on $`V`$ and its restriction $`Q_k(x):U\to W`$ have bounded inverses up to $`\equiv`$. Use the lower singular value estimate of §2, also valid on the restriction by min-max, then item 2.

All inverse symbols below mean these truncated maps, chosen grade by grade.

## 4. The diagonal block is of order $`\sqrt t`$

For fields in $`W`$ write

```math
A_i=\begin{pmatrix}0&P_i\\Q_i&R_i\end{pmatrix},\qquad
O_i=\begin{pmatrix}0&P_i\\Q_i&0\end{pmatrix}.
```

Labels on a product can stand for different fields. First fix a negative label $`k`$ on the primary $`x`$. For any other label $`i\ne-k`$, reading the first column of (2) gives

```math
P_i Q_k=P_k Q_i+e\,B_i,\qquad
R_i Q_k=R_k Q_i+e\,C_i
```

with $`B_i,C_i`$ bounded in measure by §2. Choose labels $`j,-j`$ on $`x`$, with $`j>0`$ different from $`-k`$. Put

```math
Z=Q_j Q_k^{-1} Q_{-j}-Q_{-j}Q_k^{-1}Q_j.
```

Apply the last two identities first to $`j`$ then to $`-j`$. Multiplication by the truncated inverse gives

```math
P_k Z\equiv P_j Q_{-j}-P_{-j}Q_j+e\,B,
\qquad
R_k Z\equiv R_j Q_{-j}-R_{-j}Q_j+e\,C
```

for bounded $`B,C`$. Equation (3) shows $`P_k Z\simeq P_{xx}(j\delta) I_U`$. It also shows that **the exact difference** $`(R_jQ_{-j}-R_{-j}Q_j)/e`$ is bounded in thermal second moment at fixed $`\delta`$, since the scalar has zero lower-left block. Thus $`R_k Z/e`$ is bounded in measure. By §3, $`Z`$ has a bounded inverse up to actual negligible rank. Consequently $`R_k/e`$ is bounded in measure. The identity for $`R_i Q_k`$ now gives the same statement for every $`i`$ and every field of $`W`$, using another negative $`k`$ if necessary.

In particular $`A_i\simeq O_i`$ for $`W`$ fields. Two such odd parts commute up to $`\simeq`$ for nonopposite labels, and for opposite labels their commutator is the scalar from (3) up to $`\simeq`$. For a negative label on $`x`$ the odd part is invertible up to $`\simeq`$ by §3. The point of retaining the rate on $`R_i`$ is that the next step uses $`D_i=R_i/e`$ as a bounded family.

## 5. Eliminate the diagonal corrections

Use any homogeneous $`a,b\in W`$ at nonzero integer labels $`i,j`$ with $`i+j\ne0`$. Define $`F_{ij}`$ as the odd part of the following combination of moving modes at label $`i+j`$,

```math
\sum_{\ell\ge0} f_{i\ell} A_{i+j}\big(\pi_W(a_\ell b)\big).
```

The $`U`$ components would have zero odd part. Write $`Q(F)`$ for a lower-left block. Reading (2) before taking limits gives the **exact** equation

```math
D_i Q_j-D_j Q_i=Q(F_{ij}).
\tag{4}
```

Choose a generic positive label $`l`$ on $`x`$ and a generic negative label $`k`$ on $`x`$. Here and below generic excludes finitely many zero sums, specified by the commutations. All three labels $`i,j,l`$ are pairwise nonopposite, and $`k`$ is opposite to none of $`i,j,l,i+j,j+l,l+i`$. Apply (4) cyclically to $`i,j,l`$. Multiply the first equation on the right by $`Q_k^{-1}Q_l`$ and use cyclic versions for the others. The left sides cancel up to $`\simeq`$, because

```math
Q_j Q_k^{-1}Q_l\simeq Q_l Q_k^{-1}Q_j .
```

Indeed these are the lower-left blocks of the corresponding products $`O_j O_k^{-1} O_l`$ and $`O_l O_k^{-1} O_j`$ up to $`\simeq`$. The inverse is odd there, and its upper-right block agrees with the chosen inverse of $`Q_k`$ by uniqueness up to $`\simeq`$. The odd operators commute as ordinary operators at these labels up to $`\simeq`$. Boundedness of $`D_i`$ justifies multiplying this relation.

The result is $`\sum_{\rm cyc} F_{ij} O_k^{-1} O_l|_U\simeq0`$. Multiply on the left by $`O_k`$ and commute it past each $`F`$ to get

```math
\big(F_{ij}O_l+F_{jl}O_i+F_{li}O_j\big)|_U\simeq0 .
\tag{5}
```

Choose a further generic negative label $`m`$ on $`x`$. Commute (5) with $`O_{-l}O_m`$, which preserves $`U`$ exactly. Require $`l`$ different from $`i,j,i+j`$ and $`m`$ opposite to none of $`i,j,l,i+j,j+l,l+i`$. The labels $`j+l,l+i`$ differ from $`l`$ since $`i,j`$ are nonzero. Thus the only contributing commutator is that of $`O_l`$ with $`O_{-l}`$, a nonzero scalar up to $`\simeq`$. Division by this scalar depending only on $`\delta`$ gives

```math
F_{ij}O_m|_U\simeq0.
```

The restriction of $`O_m`$ maps $`U`$ onto $`W`$ up to actual negligible rank with bounded inverse. Consequently $`F_{ij}|_W\simeq0`$. Since $`F_{ij}`$ commutes with $`O_m`$ up to $`\simeq`$ and $`O_m`$ is invertible there, $`F_{ij}|_U\simeq0`$ too.

## 6. Extract actual coefficients

Take any homogeneous $`c\in W`$ at label $`-i-j`$. Commute its odd part with $`F_{ij}\simeq0`$. By (3) the scalar times the identity below is negligible in the sense $`\simeq`$,

```math
\sum_{\ell\ge0}\frac{(i\delta)^\ell}{\ell!}
P_{\pi_W(a_\ell b),c}\big((i+j)\delta\big).
\tag{6}
```

Replacing each $`f_{i\ell}`$ by its limit is legitimate at fixed $`\delta`$ by boundedness in measure. By §3 a scalar depending only on $`\delta`$ must then vanish for all sufficiently small $`\delta`$. For each integer pair $`i,j`$ avoiding the three forbidden zeros, (6) vanishes identically as a polynomial in $`\delta`$. These lines have infinitely many slopes. Hence the two-variable polynomial in $`i\delta,(i+j)\delta`$ is identically zero. Each $`P_{\pi_W(a_\ell b),c}`$ vanishes separately.

For $`w=\pi_W(a_\ell b)`$ of weight $`h>0`$ take all $`c\in W_h`$. The highest possible coefficient of $`P_{wc}`$ reads the vacuum multiple $`w_{2h-1}c`$ divided by $`(2h-1)!`$. By invariant adjunction this multiple is

```math
(-1)^h B\left(c,\;\sum_{r=0}^h
\frac{L(-1)^r L(1)^r}{(r!)^2}w\right).
```

The sum operator is positive definite for the Hermitian structure, since it includes the identity. It preserves $`W`$. Nondegeneracy of $`B|_W`$ forces $`w=0`$. Thus all singular products of $`W`$ with itself lie in $`U`$. For negative indices $`s`$, invariant adjunction tests $`a_s b`$ against $`c\in W`$ by products of $`L(1)^r a`$ with $`c`$ at indices $`2h-s-2-r\ge0`$, where now $`h=\mathrm{wt}(a)`$ and $`0\le r\le h`$. These also pair to zero against $`b\in W`$. This proves the proposed exact parity rule if the preceding estimates and cancellations stand up to review.

## Scope of the proposal

Only thermal equality is addressed here. An ordinary grade density converging to one half implies it by positive summation and divergence of the full character at the hot end. A bare grade limsup need not imply thermal equality by that reasoning. The proof relies on the scalar modular transformation and positive Hermitian form of the ambient theory. It supplies no quantitative uniform gap and no uniqueness assertion for a current-free holomorphic theory.
