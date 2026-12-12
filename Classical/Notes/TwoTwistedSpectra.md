# Why 24 appears in a pair of twisted spectra

[Experiment guide](../TestingTheMonster.md) · [The general bound](TwoCurrentTests.md) · [Finite calculations](twisted_counts.py)

**AI-generated research note · 12 December 2026 · Proposed argument for review.** The short calculation below concerns inversion orbifolds of rootless lattices and a specified family of symmetries. It makes no claim of novelty or of a universal law of quantum gravity.

## A prediction one can check

Take two symmetry operations from the momentum characters described below. They commute on the original lattice part and anticommute on the added part. Put each operation separately around a spatial circle as a boundary condition. Count the states of conformal weight one in the two resulting sectors, obtaining $k$ and $l$.

**Claim. If one count is at least 25, the other is at most eight. In particular the largest possible value of the smaller count is 24. The Leech example attains it.** The ambient rank is allowed to vary.

There is a useful consequence. The original orbifold sign has count equal to the rank. If two such incompatible momentum signs each match just this one count of the original sign, the rank must be 24. Equality of their full spectra with the original sign is unnecessary. The restriction to momentum signs matters.

## The geometry in isolation

Let $L$ be a positive definite integral lattice of minimum squared length at least four. For $a\in L/2L$ let $m(a)$ count the pairs $\{\pm x\}$ of squared length eight in that class. Suppose $(a,b)$ is odd. Then

$$
m(a)\ge25\quad\Longrightarrow\quad m(b)\le8 .
$$

Here is a proof. Distinct pairs in one class give orthogonal lines. Both half-sum and half-difference are nonzero lattice vectors and their squared lengths add to eight. Each must have squared length four.

Suppose we have 25 representatives $x_i$ in the first class and nine $y_j$ in the second, one per line. Form the $25\times9$ matrix $M_{ij}=(x_i,y_j)$. Every entry is odd. Orient the representatives to make the first column and row congruent to 1 modulo four. Then **every** entry is 1 modulo four, since

$$
(x_i-x_1,y_j-y_1)\in4\mathbb Z .
$$

Each set divided by $\sqrt8$ is orthonormal, so $M/8$ has operator norm at most one.

For two different columns $j,h$, the vector $(M_j+M_h)/2$ has squared length at most $64/2=32$. It has 25 odd entries. If even one had magnitude at least three, the squared length would be at least $24+9=33$. Thus any two distinct entries in a row, counted by position, add to $2$ or $-2$.

Fixing the first entry leaves the other eight positions at most two possible values. A repeated value has to be $1$ or $-1$, hence $1$ by the congruence. Every other entry is therefore $1$ or $-3$, with at most one $-3$. Each row sum is at least five. Applying $M$ to nine ones gives the contradiction

$$
625=25\cdot5^2\le\|M\mathbf1\|^2\le 8^2\cdot9=576 .
$$

This proof uses neither unimodularity nor a classification theorem.

## How the geometry becomes a state count

Now let $L$ be even, unimodular and rootless, of rank $n\ge24$. Use the holomorphic inversion orbifold $W=V_L^+\oplus T_{\mathrm{int}}$, and let $z$ be the sign of its second summand. Take nonzero classes $a,b$ with $(a,b)$ odd and $(a,a),(b,b)$ divisible by four. Their momentum characters lift to involutions $s_a,s_b$ of $W$. On old momentum $v$, the first acts by $(-1)^{(a,v)}$. The standard twisted representation gives

$$
s_as_bs_as_b=z.
$$

See [Dolan, Goddard and Montague, equations (5.34)–(5.45)](https://arxiv.org/pdf/hep-th/9410029#page=33) and the [local centralizer and sign calculation](InversionSigns.md#the-ingredients). The two lifts of either character give identical traces, since conjugating by the other sign exchanges them. In particular the trace on the added part is zero in each grade.

Write $q=e^{2\pi i\tau}$ and $Z_s(\tau)=\mathrm{Tr}_W(s q^{L_0-n/24})$. The modular substitution $-1/\tau$ changes the insertion into a twisted boundary condition, with coefficient one by [van Ekeren, Möller and Scheithauer, §5, especially Proposition 5.5](https://arxiv.org/pdf/1507.08142#page=13). For $s=s_a$ the retained part is obtained by averaging over lattice inversion. Poisson summation and the eta transformation give

$$
Z_{s_a}(-1/\tau)=\frac12\left(
\frac{\Theta_{L+a/2}(\tau)}{\eta(\tau)^n}
+2^{n/2}\left(\frac{\eta(\tau)}{\eta(\tau/2)}\right)^n
\right).
$$

The [graded trace calculation](InversionSigns.md#above-rank-32) gives this transformation before taking any coefficients. It works for $n\ge24$ when the lift is specified.

After restoring the shift $q^{n/24}$, the second term starts at $n/16>1$. The shifted lattice contains no zero vector. The coefficient of $q$ is therefore half the number of shifted vectors of squared length two, exactly $m(a)$ by doubling. The same calculation gives $m(b)$. For the original sign $z$ the corresponding weight-one states are the $n$ odd oscillators of the original lattice, since there are no roots and the inversion twist starts above one. This proves the prediction.

## Attainment and scope

Two explicit Leech frames are given in the [earlier coordinate calculation](HairFiniteMatching.md#a-change-with-a-large-simple-singular-value). In units of $1/\sqrt8$ use the 24 vectors $8e_i$ and the following 24 rows. Choose a triple of positions. Three rows have $5,-3,-3$ in the three possible orders on the triple and ones elsewhere. For each of the 21 Golay octads through the triple put $-3$ in its five other positions and ones elsewhere. Each cross inner product is odd. A [finite calculation](twisted_counts.py) checked the lattice conditions, all half-differences within each frame, orthogonality and the 576 cross entries. The counts are $24,24$.

The condition of **both counts equal to 24** does not fix the ambient rank. In the same lattice construction one may take $L=\Lambda\oplus\Lambda$ and use the two classes supported on the first factor. A representative with nonzero second component in $2\Lambda$ would already cost squared length at least 16, so both counts remain 24 at rank 48. The original sign now has count 48. This explains why requiring the two counts to match that sign is a stronger physical input. The new pair at rank 48 cannot be conjugates of the original sign.

## Why this is a physics question

In a chiral conformal field theory, an ordinary finite symmetry has an associated invertible topological line. Combining lines implements the group law, as explained by [Volpato, §2, equation (2.14)](https://arxiv.org/pdf/2412.21141#page=7). A time insertion and a spatial twist are two descriptions related by modular inversion. The two different twists here are measured in separate partition functions. We never put a noncommuting pair around the two cycles of an unpunctured torus.

For the Monster the alternating product inserts $z$, the class $2B$ sign. At weight two its trace is $98,580-98,304=276$. The spatial twist has 24 states of weight one. Both numbers occur explicitly in [Paquette, Persson and Volpato, equations (6.8)–(6.14)](https://arxiv.org/pdf/1601.05412#page=44), where these series enter a supersymmetric state count in a heterotic string model. That work uses the Monster theory as input.

**Next question.** Can one derive a comparable bound from consistency of symmetry lines and their twisted spectra without first providing lattice coordinates? As a control, a decoupled second theory leaves the thermal ratio $Z_g(\tau)/Z_1(\tau)$ unchanged for any operation on the first factor. Any argument that purports to force the full central charge must explain how it excludes that example. A concrete test is whether the states revealed by each boundary condition account for the full stress tensor or leave a separate positive-energy sector. The [stress overlap calculation](TwoCurrentTests.md#2-what-the-fraction-measures) gives a precise formulation. No physical principle requiring exhaustive recovery has been established.

[Licenses and reuse](../../LICENSING.md)
