# Four Casimirs and the equality case at central charge 24

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

Suppose a positive real vertex operator algebra of CFT type has central charge 24, no states of weight one and 196,883 primary states of weight two. We give a local argument that its complexification is strongly rational and holomorphic. Four vacuum descendants suffice. One combination of their zero modes tests whether a new state can be orthogonal to all derivatives and to the products $a_{(-2)}b$ with $a$ of weight two. A second combination tests the bottom of a module. Neither calculation uses the character or a symmetry group as input.

## 1. The reduction

Let $V$ denote the complexification. Put $B=V_2$, $P_h$ the Virasoro primaries in weight $h$, $P=P_2$, $d=\dim P=196883$. We use the real positive invariant form with vacuum norm one, extended bilinearly or as a Hermitian form as appropriate. Write $Y(a,z)=\sum a_j z^{-j-1}$, $T=L_{-1}$ and $o(a)=a_{\mathrm{wt}(a)-1}$. The conformal vector is $\omega$.

**Theorem.** Under the hypotheses of the abstract,

$$
 V_h=T V_{h-1}+\operatorname{span}\{a_{-2}b:a\in B,\ b\in V_{h-3}\}\qquad(h\ge5).
 \tag{1}
$$

The quotient $R=V/C_2(V)$ has the following dimensions. Here $C_2(V)$ is the span of all $a_{-2}b$.

| Weight | 0 | 1 | 2 | 3 | 4 | Higher |
|---|---|---|---|---|---|---|
| Dimension | 1 | 0 | 196,884 | 21,296,876 | 842,806,210 | 0 |

Every weak module is a direct sum of copies of $V$. In particular $V$ is holomorphic, with character $j-744$.

[Miyamoto, Theorem 1](https://arxiv.org/pdf/2312.02427#page=2) proves the same cutoff for $C_2$ from the full character and a nonsingular invariant form using the Borcherds Lie algebra. Here positivity and a single dimension give a different starting point. Formula (1) also restricts the first entry in the spanning products.

This identifies the remaining problem precisely. Among algebras with the stated positive real form, the equality condition and the usual strongly rational holomorphic condition at charge 24 with $V_1=0$ select the same class. In the reverse direction this follows from the character. The question whether this class contains anything besides Moonshine is open.

## 2. The four states

Take a real orthonormal basis $p_i$ of $P$. Use the pair map $C_n(H)=\sum H_{ij}(p_i)_{3-n}p_j$ and its primary part $B_n(H)$. Put $\lambda_n=C_n(I_P)$. The two inputs from [the bound](Capacity.md) and the [vacuum projection calculation, §§1–2](../Calculations/Extremal/Equality.md) are

* $\lambda_2=d\omega/6$ and $\lambda_4,\lambda_6,\lambda_8,\lambda_{10}$ are vacuum descendants.
* On ordered tensors $B_3^*B_3$ and $B_4^*B_4$ are respectively 564 and 54 times orthogonal projections of ranks 21,296,876 and 842,609,326. The three symmetric matrix spaces $\mathbb C I_P$, $\operatorname{im} B_2^*$ and $\operatorname{im} B_4^*$ are mutually orthogonal, and $B_2$ is onto $P$.

Only the finite Gram calculations in those references are needed. In particular no character equation enters here.

On any vector killed by the positive Virasoro modes the zero mode of $\lambda_n$ is a polynomial $f_n(L_0)$. For a vacuum descendant $a$ of weight $s$,

$$
 o(L_{-k}a)=(-1)^k o(a)((k-1)L_0+s)\qquad(k\ge2)
$$

on such vectors. Indeed the iterate for $\omega_{1-k}a$ has only the $T$ and $L_0$ terms surviving, with $a_s T v=s\,o(a)v$. Strictly lowering modes of vacuum descendants kill $v$ by ordering the Virasoro modes. This argument does not require an $L_0$ eigenvector.

Thus for every partition $p$ of $n$ with parts at least two, replace $L_{-p_1}\cdots L_{-p_r}\mathbf1$ by $\prod_i((p_i-1)h+\sum_{j>i}p_j)$ for even $n$. The [exact check](../Calculations/Extremal/four_modes.py) computes all coefficients. The two combinations needed below are

$$
\begin{aligned}
 f_{10}(h)-10f_8(h)+45f_6(h)-92f_4(h)+56dh/6
 &=\frac{h(h-2)(h-3)(h-4)(7h-27)}{60}=:F(h),\\
 f_6(h)-3f_4(h)+2dh/6
 &=2h(62h^2-217h+187)=:G(h).
\end{aligned} \tag{2}
$$

## 3. A polynomial test for a missing product

Work over the positive real form in §§3–4, then complexify. Define $W_h$ as the orthogonal complement of the right side of (1), also allowing lower $h$ with negative grades zero. By adjunction $v\in W_h$ satisfies $L_1v=0$ and $a_4v=0$ for $a\in B$. Commuting with $L_1$ gives $(p_i)_j v=0$ for all $j\ge4$, and $L_jv=0$ for $j\ge3$ using $\omega$. These conditions are preserved by $L_2$. In particular $L_2 W_h\subset W_{h-2}$.

For $v$ killed by all $(p_i)_j$ with $j\ge4$, set

$$
 Xv=\sum_i(p_i)_1(p_i)_1v,\quad
 Yv=\sum_i(p_i)_0(p_i)_2v,\quad
 Zv=\sum_i(p_i)_{-1}(p_i)_3v .
$$

The iterate for $(p_i)_{3-n}p_i$ gives the following table of coefficients.

| State | $X$ | $Y$ | $Z$ |
|---|---:|---:|---:|
| $o(\lambda_4)-dL_0/6$ | 1 | 2 | 2 |
| $o(\lambda_6)-dL_0/6$ | 3 | 7 | 10 |
| $o(\lambda_8)-dL_0/6$ | 5 | 16 | 35 |
| $o(\lambda_{10})-dL_0/6$ | 7 | 29 | 84 |

In detail the rightmost modes $j=0,1,2,3$ have coefficients $\binom{n-4+j}{j}$ and left index $2-j$. Commuting the $j=0$ term gives $Y+dL_0/6$ since $\sum_i[(p_i)_2,(p_i)_0]=o(\lambda_2)$. The other half of the iterate contributes one extra $Z$ at $n=4$ only.

The combination of rows with coefficients $-92,45,-10,1$ cancels all three columns. For $v\in W_h$ pair this identity against any $u\in P_h$. On the **left** each $o(\lambda_n)$ may be replaced by $f_n(h)$ in this pairing. Indeed the Virasoro family generated by $u$ and its orthogonal complement are invariant, and the weight-$h$ part of that family is just its highest line. We need this observation because $L_2v$ may be nonzero. We get

$$
 F(h)(u,v)=0 .
$$

In particular $W_h$ has zero projection on $P_h$ for every integer $h\ge5$.

**Two low grades.** Every primary of weight three or four belongs to $W_h$. At weight three the only extra tests are $a_{-2}\mathbf1=Ta$. At weight four the second entry would be in $V_1=0$. Solving the first three rows on a unit primary gives $(Yv,v)=564$ at weight three and $(Zv,v)=54$ at weight four. These quantities are respectively $\|B_3^*v\|^2$ and $\|B_4^*v\|^2$. The intermediate vectors $(p_i)_2v$ or $(p_i)_3v$ of weight two have no $\omega$ component, by pairing against $(p_i)_0\omega$ or $(p_i)_{-1}\omega$, both Virasoro descendants. Thus the two pair maps span their full primary spaces, giving the dimensions from §2.

## 4. Eliminating descendants

A vector in $W_h$ pairs to zero with every descendant having an outer $L_{-1}$ or $L_{-j}$ for $j\ge3$. A factor $L_{-1}$ farther inside may be commuted to the left at the cost of terms with a mode of index at most $-3$. Thus only pure powers of $L_{-2}$ can contribute.

For $h=5,6$ we already know the primary part of $v\in W_h$ is zero. Test against $C_h(H)$, which is perpendicular to $v$ since $(p_i)_{h-1}v=0$. In its descendant expansion keep only the pure powers just described. The [Gram rule](Capacity.md) gives

$$
\begin{aligned}
 C_5(H)&\equiv \tfrac{17}{141}L_{-2} B_3(H),\\
 C_6(H)&\equiv \tfrac{124}{d}(\operatorname{tr} H)L_{-2}^3\mathbf1
 +\tfrac{60}{6929}L_{-2}^2 B_2(H)
 +\tfrac19 L_{-2} B_4(H)
\end{aligned}
$$

where equivalence means equal pairings with $W_h$. In the first line take skew $H$. In the second take symmetric $H$ successively on the three mutually orthogonal source spaces of §2. Each displayed coefficient is nonzero, and the maps are onto their respective primary spaces. Thus $v$ pairs to zero with every remaining descendant. This proves $W_5=W_6=0$.

For $h\ge7$, induction gives $L_2 W_h=0$. Since $L_1$ also vanishes, these vectors are primary. Section 3 now gives $W_h=0$, proving (1).

Translation satisfies $Ta=a_{-2}\mathbf1$. In weights at most four the absence of weight one gives $C_2(V)\cap V_h=T V_{h-1}$ just by counting weights. The surviving pieces are the vacuum, $B$, $P_3$ and, in weight four,

$$
 R_4=\mathbb C [L_{-2}^2\mathbf1]\oplus [L_{-2} P]\oplus [P_4].
$$

Independence follows from the Virasoro Gram matrices, or the descendant bases modulo translation. This gives the dimension table. It also proves generation by $B$ since the two pair maps onto $P_3$ and $P_4$ use only weight-two inputs and Virasoro modes.

## 5. The bottom of every module

For a weak module write $\Omega$ for the vectors killed by every mode of negative degree. For $v\in\Omega$ the operators $Y,Z$ of §3 vanish. The four rows apply as vector identities. Combining all four, and then the first two alone, gives

$$
 F(L_0)v=G(L_0)v=0 .
$$

The greatest common divisor in (2) is $h$. Hence $L_0v=0$ even without an eigenvector assumption. The vector $Tv$ is now Virasoro highest of weight one if nonzero. Since $(p_i)_jTv=j(p_i)_{j-1}v=0$ for $j\ge3$, the four-row cancellation still applies. But $F(1)\ne0$, so $Tv=0$.

For each state $a$, truncation and $[T,a_j]=-j a_{j-1}$ now give $a_jv=0$ for all $j\ge0$ by descent. The iterate identity implies $a\mapsto a_{-1}v$ is a module homomorphism from $V$. For nonzero $v$ this embeds a copy of $V$, which is simple by its nondegenerate form and CFT type.

To see rationality, take an admissible module graded by the nonnegative integers. Suppose the grades below $r$ are covered by a direct sum $S$ of vacuum copies generated in those grades. Every vector of grade $r$ maps to $\Omega$ in the quotient, so its $L_0$ image belongs to $S(r)$. On $S(r)$ this operator is invertible, since each older vacuum has smaller degree. Correct each lift of a basis of the quotient in grade $r$ by a vector in $S(r)$ to get weight zero. Lowering modes then take it into $S$ at negative conformal weight, hence kill it. These corrected lifts generate independent vacuum copies modulo $S$. Indeed any nonzero relation submodule among such copies would contain a simple copy and thus a nonzero vacuum combination. Induction proves the decomposition without a finite-dimensionality assumption on the admissible grades.

By [Abe, Buhl and Dong, Theorem 4.5](https://arxiv.org/pdf/math/0204021#page=9), rationality and $C_2$-cofiniteness here give regularity. Every simple ordinary module is a vacuum copy by the same bottom argument. The invariant form supplies self-contragredience. The character follows by modular invariance, or by the [independent calculation via Tuite and Van](../Calculations/Extremal/Equality.md). No automorphism has been assumed or constructed.

## 6. What is left of the symmetry question?

The [companion paper](Quadrics.md) shows how to recover the weight-two multiplication from either of two structures on this finite quotient. The [weight-twelve calculation](../Calculations/Extremal/Higher.md) tests a different possibility. The first nonzero primary component of the diagonal sum acts scalarly on primary spaces through weight five. Its first splitting, at weight six, separates a space already obtained from pairs. Its spectral signs alone cannot supply the missing automorphism.

[Exact checks](../Calculations/Extremal/four_modes.py) · [Licenses and reuse](../../LICENSING.md)
