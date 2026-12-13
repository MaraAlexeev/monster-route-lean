# Counting neutral combinations of free strings

[Literature survey](../ResearchConnections.md) · [The circle argument](WindingGap.md) · [Reproduce the coefficients](literature_checks.py)

**Calculation for review · 12 December 2026.** This note extracts one coefficient from a free string model. The extremal comparison concerns that coefficient. We have no derivation of a vacuum selection rule at nonzero string coupling.

## Why count these states?

In two spacetime dimensions a vacuum can carry a winding or momentum charge. Some excitations may be needed just to cancel that charge. In a different, noncritical model, [Seiberg, §6](https://arxiv.org/pdf/hep-th/0511220#page=12) explains why both charges deserve attention. In the critical Monster model, [Paquette, Persson and Volpato (PPV), §3.3](https://arxiv.org/pdf/1601.05412#page=17) identify a vacuum winding of $-24$ and a condition of zero total winding for coupling to dynamical gravity and a two-form field. They deliberately study the larger free theory.

Ask which twist gives the largest coefficient if we project the free oscillator product onto **both** zero total winding and zero total momentum. The second projection is a diagnostic here. It needs a separate physical justification in the shifted model. [Harrison and collaborators, §5 and Appendix A](https://arxiv.org/pdf/2107.03507#page=27) discuss the distinction between free indices and dynamical backgrounds.

## Which models and which charges?

Take a type-zero, fixed-point-free Leech isometry of order $n>1$ whose twisted lowest weight exceeds one. Its orbifold is Moonshine by [Carnahan, Theorem 4.5](https://arxiv.org/pdf/1707.02954#page=10). The result below compares these presentations of the same endpoint. It cannot prove why this class of backgrounds is selected.

Use the **Moonshine** presentation of the shifted circle, with the corresponding dual automorphism. This interchanges the winding and momentum labels relative to the Leech presentation of the [gap calculation](WindingGap.md#the-spectrum-being-tested). The free oscillator product of [PPV, equation (5.49)](https://arxiv.org/pdf/1601.05412#page=37) has a vacuum factor $x^{-24}$, with no momentum offset. Each creation mode in the large-radius expansion has positive winding. The charge swap and absence of crossings give nonnegative momentum. Thus a state with total momentum zero can only use oscillators with momentum zero. The same restriction can be read from [PPV, §5.3 and the order-two example](https://arxiv.org/pdf/1601.05412#page=44).

Let $c_j$ be the multiplicity of the phase $\exp(2\pi i j/n)$ among the 24 Leech currents. In particular $c_0=0$. Exchanging the cyclic sector labels identifies the zero-momentum states of winding $k$ with the Leech currents of phase $k$ modulo $n$. The opposite sign convention gives the same count by reality. The right sector supplies 24 copies.

## The finite test

Define the unsigned and signed coefficients by

$$
D_\pm=[x^{24}]\prod_{k=1}^{24}(1\pm x^k)^{24c_{k\bmod n}} .
$$

The minus sign is the oscillator supertrace in the PPV convention. The plus sign counts occupation patterns using the fermionic free Fock description [PPV, §3](https://arxiv.org/pdf/1601.05412#page=14). Neither includes an independent count of a gravitational completion. Terms beyond 24 cannot contribute.

**Inversion uniquely maximizes both the unsigned coefficient and the absolute signed coefficient in this family.** No enumeration of conjugacy classes is needed.

For inversion all the allowed windings are odd. Any collection summing to 24 therefore has an even number of occupied modes, so the two coefficients agree. The 576 modes of winding one alone give $D_+\ge\binom{576}{24}$.

For $n>2$ the first phase and its conjugate are different. Their multiplicities agree, so $c_1\le12$. Even if we allow 576 slots at every greater winding, we get

$$
|D_-|\le D_+\le [x^{24}]\,(1+x)^{288}
\prod_{k=2}^{24}(1+x^k)^{576}.
$$

The inversion lower bound exceeds this upper bound by a factor greater than 783,312. This large difference comes primarily from the number of ways to distribute 24 units among the cheapest modes.

| Leech twist | Unsigned count, rounded | Signed count, rounded |
|---|---:|---:|
| Inversion | $1.84\times 10^{42}$ | $1.84\times 10^{42}$ |
| Fixed-point-free order 3 | $4.35\times 10^{35}$ | $3.06\times 10^{33}$ |
| Fixed-point-free order 5 | $9.03\times 10^{28}$ | $-1.41\times 10^{24}$ |
| Fixed-point-free order 7 | $1.69\times 10^{25}$ | $-3.11\times 10^{19}$ |
| Fixed-point-free order 13 | $2.45\times 10^{19}$ | $2.93\times 10^{12}$ |
| Order 6 obtained below | $5.86\times 10^{27}$ | $5.86\times 10^{27}$ |

For the primes the nonzero phases have equal multiplicity $24/(n-1)$. The [script](literature_checks.py) computes each coefficient by binomial multiplication and independently by the logarithmic derivative. Both algorithms use integers. They check the extraction. The physical assumptions require a separate argument.

## A counterexample to a simpler idea

Could the absence of cancellation between signs alone select inversion? Take a Mathieu permutation of cycle shape $1^6 3^6$ acting in Leech coordinates. See [Cheng and Duncan, Table 1](https://arxiv.org/pdf/1201.4140#page=2) and the [Golay coordinate description](https://arxiv.org/pdf/2102.08163#page=2). Negate its action. Among the sixth roots of unity the nonzero multiplicities are now $c_1=c_5=6$ and $c_3=12$. The oscillator weight is $7/6$, so this is a fixed-point-free type-zero example in our family. All occupied windings are odd again. There is no cancellation.

This differs from the [order-six example giving a reflection](TwoDescriptions.md#why-the-two-constructions-agree). That example negates an order-three rotation with **no** invariant directions and has lowest weight $5/6$. Here the order-three permutation fixes twelve directions. The distinction matters more than the common order.

The same construction works at five primes. [A Mathieu eta product in the string count](MathieuCount.md) explains the formula and why the example at 23 limits a possible interpretation in K3 physics.

## The physical question

Does imposing the dynamical charge constraints of the shifted model give this coefficient a protected interpretation? Derive the winding and momentum conditions separately, including the vacuum contributions and the effect of the extra strings. Compare the two dual presentations before turning on interactions.

Three negative outcomes would be informative. If only winding is constrained, the extra momentum projection needs another motivation. If additional states contribute, the finite count must be redone. If the count is invariant when the charges are exchanged, it cannot explain which circle direction should be distinguished. Indeed, simultaneously imposing zero on both charges is already symmetric under exchange.

Even a protected count would leave a further question. What physical ensemble, if any, compares different twists by this degeneracy? Quantum consistency by itself does not assert that the largest degeneracy wins.
