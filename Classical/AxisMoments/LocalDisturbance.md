# Can a small change in local probabilities reveal the Monster?

[Overview](README.md) · [The two sign possibilities](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) · [The multiplication test](ReversedDirections.md) · [Reproduce the numbers](channel_checks.py)

**Classical research draft for review · 12 December 2026.** AI-generated. The argument uses published results on conformal nets and the project's proposed involution calculation. The existence question remains open.

Imagine repeating the same process many times and averaging over the number of repetitions. Ask two questions about the resulting average.

1. **How much can a local measurement change?** Even for the most sensitive yes-or-no measurement and the most favorable input state, require the probability change to be uniformly below two thirds.
2. **How many directions are lost at one energy?** Ask that at some energy more than half the independent directions disappear from the average.

Under the hypotheses below, **a process passing both tests exists if and only if the theory is Moonshine**. There is no need to specify the energy, a subspace, an exact reversal or an automorphism. The first test is demanding. It controls all local effects and all normal states of an interval. The second concerns a whole energy level, with no selection of favorable directions.

**Why the two tests work together.** The local algebras restrict the possible amounts of disturbance. Below two thirds the only nontrivial possibility is exactly one half. The average is then an equal mixture of doing nothing and applying a single symmetry of order two. There are only two possible trace series for this symmetry. In one series the directions it fixes are always in the majority. In the other the directions it reverses are in the majority at energy three. This second symmetry leads to the Leech lattice and hence to Moonshine.

**What the physics has yet to explain.** Keeping only the stress tensor easily passes the second test and fails the first as badly as possible. The identity passes the first and fails the second. We have no principle that makes the same process pass both. The result is a reformulation and a restriction on possible constructions.

## A precise experiment

Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type, central charge 24, $V_1=0$, with a compact real form and positive invariant inner product. Work with its strongly local unitary realization $\mathcal A$. One can take strong locality as an additional hypothesis, or use [Family 280, Theorem 1.1(1)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Strongly-rational-unitary-vertex-operator-algebras-and-conformal-nets-September-25-2026/build/main.tex). This note does not verify that input.

Use a compatible channel $\Phi$ in the sense of [Bischoff, Del Vecchio and Giorgetti, Definition 4.1](https://arxiv.org/pdf/2204.14105#page=8). Its maps on the interval algebras are normal, unital and completely positive. They preserve the vacuum, respect Möbius covariance and fix the Virasoro subnet. We allow nonextreme channels. The contraction $T(x\Omega)=\Phi_I(x)\Omega$ commutes with the conformal action.

Let $E$ be the pointwise ultraweak limit of the averages of $\Phi^j$ for $0\le j<m$ as $m\to\infty$. Its implementation $P$ is projection onto the fixed vectors of $T$. For one interval $I$, put

$$
D=\sup_{0\le x\le1,\ \rho}|\rho(x)-\rho(E_I(x))|,
 \qquad
 L_h=1-\frac{\operatorname{Tr}_{V_h} P}{\dim V_h}.
$$

Here $\rho$ ranges over normal states of $\mathcal A(I)$, and $V_h$ is a nonempty full eigenspace of $L_0$. The two tests are $D<2/3$ and $L_h>1/2$ for some $h$. Covariance makes $D$ independent of $I$. The limit is taken before the supremum.

The second number is the fraction of directions perpendicular to the surviving space in that grade. Equivalently, $1-L_h$ is the long-time mean of the real autocorrelation $(v,T^jv)$ averaged over an orthonormal basis of the grade. It counts vector directions, with no interpretation as an entropy or a count of distinguishable density matrices.

**Why the limit exists.** The fixed algebras form a conformal subnet $\mathcal B$ by [Proposition 4.14](https://arxiv.org/pdf/2204.14105#page=12). The contraction mean ergodic theorem gives strong convergence of the vector averages. For any local $x$ the operator averages are bounded. Any ultraweak cluster point is fixed by normality and telescoping, and acts on the vacuum as $Px\Omega$. The separating property of the vacuum gives uniqueness. Cyclicity shows that $P$ projects onto the closure of $\mathcal B(I)\Omega$. This identifies the limit with the normal vacuum-preserving expectation of [Remarks 2.5–2.7](https://arxiv.org/pdf/2204.14105#page=5). Conversely every such expectation is already a permissible process.

## Why two thirds is a boundary

Suppress the interval. Write $M=\mathcal A(I)$ and $N=\mathcal B(I)$. Let $\lambda$ be the largest constant such that $E(x)\ge\lambda x$ for all $x\ge0$. Then

$$
D=1-\lambda.
$$

Indeed normal states measure the norm of a self-adjoint operator. Applying the order inequality to an effect and its complement bounds both signs of the difference by $1-\lambda$. Conversely, given $x\ge0$, put $a=E(x)+\varepsilon 1$ and $y=a^{-1/2}xa^{-1/2}$. Bimodularity gives $E(y)\le1$. By scaling the definition of $D$,

$$
(1-D)\|y\|\le \|E(y)\|\le1 .
$$

For $D<1$ conjugate the resulting bound on $y$ back and let $\varepsilon$ decrease to zero. The case $D=1$ already follows from the first inequality.

The inclusion is irreducible because $N$ contains the Virasoro algebra. Thus the normal faithful expectation is unique. For these type III factors the [Pimsner–Popa formula](https://arxiv.org/pdf/1608.00253#page=15) gives $[M:N]=1/\lambda$, with infinity allowed. The second test excludes the identity. The first gives index strictly less than three. By [Carpi, Kawahigashi and Longo, Theorem 2.3](https://arxiv.org/pdf/1002.3710#page=5) the only possibility is **two**.

Here is how to recover the symmetry. Set $s=2E-\mathrm{id}$. This map is positive by the order bound. It is completely positive since it is $N$-bimodular. For any positive matrix $[x_{ij}]$ choose isometries $v_i\in N$ with orthogonal ranges. Apply positivity to $\sum v_i x_{ij}v_j^*$ and compress by $v_i^*,v_j$ to get $[s(x_{ij})]\ge0$. Since $s^2=\mathrm{id}$, Schwarz in both directions gives multiplicativity. The interval maps are compatible, covariant and vacuum preserving. They define a symmetry of the net and hence of the VOA by [Carpi, Kawahigashi, Longo and Weiner, Theorem 6.9](https://arxiv.org/pdf/1503.01260#page=53). On vectors the sign is $2P-1$.

Thus the symmetry comes from the **average**. The original process could itself be the projection $E$. For a nontrivial sign the average $(\mathrm{id}+s)/2$ has $D=1/2$, also directly by the upper bound and any nonzero self-adjoint odd operator rescaled to give an effect.

## Why a majority at any one energy suffices

Since $E=(\mathrm{id}+s)/2$, the loss exceeds half just when the trace of $s$ on the full energy level is negative. Use the [involution calculation](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state), which starts with an arbitrary involution in a candidate theory. With $q$ the character variable, put

$$
t=q^{-1}\prod_{m>0,\ m\ \mathrm{odd}}(1-q^m)^{24}.
$$

The two possibilities for $\operatorname{Tr}_V(s q^{L_0-1})$ are

$$
F_0=t+24,\qquad F_1=t+24+4096/t .
$$

A short counting argument shows that **every occupied grade has positive trace in the second case**. The coefficient of $q^n$ in $t$ has sign $(-1)^{n+1}$ whenever nonzero. Its absolute value counts partitions of $n+1$ into odd parts with 24 colors, each colored part available once. Euler's identity, applied in each color, gives $1/t=q\prod_{m\ge1}(1+q^m)^{24}$. Its coefficient counts partitions of $n-1$ with the same rule and all part sizes available.

For even $n\ge2$ remove two units of size from a partition of $n+1$. Order the colors once to settle ties.

* With at least two ones, remove the first two. At most $\binom{24}{2}=276$ preimages are possible.
* With no ones, decrease a smallest part by two. It becomes uniquely smallest, giving at most one preimage.
* With exactly one part of size one, remove it and decrease a smallest remaining part by one. The changed part is the unique even part. Only the color of the removed one is unknown, giving at most 24 preimages.

The first count is therefore at most $301$ times the second, and $301<4096$. For odd $n\ge1$ the two contributions already agree in sign. The vacuum has trace one and weight one is empty. This proves the assertion without truncating the series.

Consequently the majority must come from $F_0$. In fact the first two occupied grades above the vacuum give the following numbers.

| Full energy level | Dimension | Trace for $F_0$ | Trace for $F_1$ |
|---|---:|---:|---:|
| 2 | 196,884 | 276 | 4,372 |
| 3 | 21,493,760 | −2,048 | 96,256 |

At energy three, $F_0$ loses **10,747,904 directions**, just 1,024 more than half. At energy two it loses 98,304. The argument works even if one initially detects the excess at a much higher energy.

**From this sign to the Monster.** In the $F_0$ branch the twisted theory supplies 24 currents. In the cyclic orbifold the reverse involution negates every current because the original theory has none. The bracket of two currents would be fixed, so it vanishes. The resulting abelian current algebra identifies the Leech lattice theory. The reverse involution is conjugate to the lift of lattice inversion. Reversing the construction gives Moonshine. This uses [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3) and [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142#page=21), with the hypotheses checked in the linked involution argument. Conversely the usual grading sign on Moonshine gives $F_0$ and the required average. [CKLW, Theorem 8.15](https://arxiv.org/pdf/1503.01260#page=65) identifies the full symmetry group of the Moonshine net with the Monster.

## What fails

**Thermal averaging hides the majority.** For every real $0<q<1$ the product $t$ is positive, so both $F_0$ and $F_1$ are strictly positive. The thermally weighted fraction lost is

$$
\frac12\left(1-\frac{F_i(q)}{\operatorname{Tr}_V q^{L_0-1}}\right)<\frac12 .
$$

Thus a single ordinary thermal average fails even in the target theory. Energy resolution matters. This does not preclude extracting individual coefficients from the entire temperature dependence.

**The strict two-thirds bound matters.** On Moonshine take a symmetry $g$ of class 3A. Its [trace at weight two](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1564-12.pdf#page=8) is 783. The expectation $(1+g+g^2)/3$ loses 130,734 directions at weight two and has index three, so $D=2/3$. Its reflection cannot be an automorphism. Every compatible channel fixing this particular subnet pointwise is a mixture of $1,g,g^2$ by [Bischoff, Del Vecchio and Giorgetti, Corollary 5.5](https://arxiv.org/pdf/2204.14105#page=13). Its real part is at least $-1/2$. This defeats extraction of a sign from that average. Moonshine itself of course has signs.

**One application can be misleading.** Mix the successful expectation with a small positive amount $\varepsilon<1/3$ of the expectation onto the stress tensor subnet. The mixture still kills the same 98,304 directions at weight two and its one-step probability change is at most $(1+\varepsilon)/2$. Iteration reduces its surviving space to the Virasoro vacuum representation. Its long-time disturbance is one.

**Why keeping only the stress tensor fails.** The Virasoro expectation loses all 196,883 primary directions at weight two. Its index is infinite. At charge 24 this follows from [Carpi, Theorem 5.7](https://arxiv.org/pdf/math/0306425#page=28) and [the finite-index observation after Proposition 3.3](https://arxiv.org/pdf/math/0306425#page=17). Thus $D=1$. No decomposition of this expectation into compatible channels can give a particular symmetry $g$ positive probability $p$. Otherwise $E_{\mathrm{Vir}}(x)\ge p\,g(x)$ on positive operators. Applying $g^{-1}$ fixes the left side and contradicts infinite index. In Moonshine the group is finite, so the total probability of all symmetries is zero. This argument concerns the exact expectation on the full local algebras. It does not rule out agreement on a finite list of energy levels.

**A single symmetry-invariant prescription cannot succeed.** Suppose a rule built just from the theory selects one process and gives the same process under every internal symmetry. Its average then commutes with every symmetry, so $2E-\mathrm{id}$ would be central. In Moonshine this is impossible for a nontrivial sign because the Monster is nonabelian simple. This rules out such a prescription even on the example it is meant to explain. It leaves open a family of processes that symmetries permute, or a process depending on the choice of a state.

## The remaining physical question

Among all compatible processes that lose a majority in one energy level, how small can the worst local change be? The stress tensor gives an admissible process. The proof shows that the infimum is either **one half**, attained by the required sign average, or **at least two thirds**. A proof of any uniform upper bound strictly below two thirds would suffice. The open step is to construct such an intermediate set of preserved observables from the local physics without already prescribing a symmetry. The index gap alone cannot do it.

A concrete search can start with subspaces of weight two. Keep the stress tensor and all fields generated by the chosen subspace. First count how many directions this preserves at weight three. Discard candidates retaining at least half. For a surviving candidate, the hard question is whether the expectation onto the generated subnet satisfies $E(x)\ge c x$ for every positive local observable, for some $c>1/3$. The count at weight three alone gives no such bound.
