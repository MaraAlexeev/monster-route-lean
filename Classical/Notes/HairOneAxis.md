# The even products of one current determine Moonshine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Suppose we can measure the square of one free current and all its even products, although the current itself is absent. On a torus a pair of insertions of that current is still meaningful locally. Transporting one insertion around the two independent cycles distinguishes four ways of imposing signs. Interchanging the cycles interchanges two of the signs. That is enough to restore a genuine current in a second theory.

Here is the precise private argument. See also the [independent audit](HairPoleReview.md).

## Claim

Let $`V`$ be unitary, strongly rational and holomorphic of central charge 24, with $`V_1=0`$. Suppose $`V`$ contains a unitary copy of the rank-one even Heisenberg algebra $`H=M(1)^+`$. Its stress tensor $`e`$ is allowed to be just one component of the total. Require the usual compatible grading and translations on $`H`$, with the remaining stress $`\omega-e`$ commuting with $`H`$. Then $`V`$ is Moonshine.

Let $`h`$ denote the formal free current, with $`h_1h=\mathbf1`$. We will take traces of actual fields of $`V`$ throughout. There is no operator $`h`$ assumed on $`V`$.

## Four contributions

The $`H`$-types in the [rank-one classification and fusion rules](https://arxiv.org/pdf/math/0310425) are the two parities $`M^\pm`$ of the ordinary zero-momentum oscillator, nonzero momentum Fock modules modulo opposite momenta, and the two parities $`T^\pm`$ of the half-integer oscillator. Their ground energies for $`e`$ are respectively $`0,1`$, the momentum energy, and $`1/16,9/16`$.

Use the algebraic orthogonal decomposition by irreducible $`H`$-copies and simultaneous complementary energy. To justify it, $`(\omega-e)_1`$ commutes with $`H`$, is self-adjoint, and has finite-dimensional eigenspaces within each total grade. Start at the least remaining total grade, fix a complementary eigenvalue and take a simple Zhu summand of the resulting finite top. Its span is simple by adjunction, since the top of the span is that same simple top and any submodule missing it has orthogonal complement containing the generators. Split off its span and iterate. The ordinary energy on each copy differs from $`e_1`$ by a constant, so this uses ordinary irreducible $`H`$-modules.

Giving sign minus to both twisted types and plus to the rest preserves multiplication by fusion. In applying fusion rules to a projection of the ambient product one must account for the complementary weights. For inputs in copies of complementary energies $`a,b`$ and projection to a copy of energy $`c'`$, multiply that projection by $`z^{a+b-c'}`$. The partial $`L_0`$ commutator gives the derivative rule after this correction. Indeed the difference between the total and partial degree operators on the two sides of the field is $`c'-b`$ and on the inserted vector it is $`a`$. Jacobi with $`H`$ holds throughout. This gives an ordinary intertwiner, justifying the use of the rank-one rule. Denote the resulting symmetry by $`s`$. We still have to prove that twisted types actually occur.

Write $`q=\exp(2\pi i\tau)`$. Split the shifted trace of $`V`$ into four series $`F_{ab}`$ indexed by bits $`a,b`$. In each copy include its full complementary shift and the common vacuum shift $`-1`$.

* A nonzero momentum copy goes entirely into $`F_{00}`$.
* An $`M^\pm`$ copy contributes half the trace over the full zero-momentum oscillator to $`F_{00}`$ and $`\pm`$ half its trace with oscillator parity inserted to $`F_{01}`$.
* A $`T^\pm`$ copy contributes half the full half-integer oscillator trace to $`F_{10}`$ and $`\pm`$ half its parity trace to $`F_{11}`$.

Thus the ordinary trace is their sum and the $`s`$-trace changes the signs on the second row. These decompositions use the same multiplicities and complementary shifts in each term, including after interchanging oscillator parity.

## A torus calculation

Use the exponential coordinate of periods $`2\pi i`$ and $`2\pi i\tau`$. Form the series


```math
K(z,\tau)=\sum_n z^{-n-1}\operatorname{Tr}_V o(h[n]h)\,q^{L_0-1},
 \qquad
 Y[h,z]=e^zY(h,e^z-1).
```


Here $`o`$ is the grading-preserving mode, extended linearly. All $`h[n]h`$ are in $`H`$. Their square-bracket weights are $`1-n`$, also for the full conformal structure since the complementary stress commutes. By [Zhu modularity](https://doi.org/10.1090/S0894-0347-96-00182-8) the sole transformation scalar is the vacuum one, equal to one at charge 24. Thus


```math
K(z/\tau,-1/\tau)=\tau^2 K(z,\tau).
```

The double pole coefficient of $`K`$ at $`2\pi i(m+n\tau)`$ is


```math
C_{mn}(\tau)=
                 \sum_{a,b=0}^1(-1)^{am+bn}F_{ab}(\tau).
```


Here is a direct check. A spatial circuit changes the sign of a half-integer mode. A time circuit crosses the trace insertion and changes sign precisely for a parity insertion. To make this continuation precise put


```math
P(z)=\frac{1}{4\sinh^2(z/2)},\qquad
 P_0(z)=P(z),\qquad
 P_1(z)=\frac{\cosh(z/2)}{4\sinh^2(z/2)}.
```


The normalized oscillator trace in sector $`a,b`$ is


```math
\sum_{l\in\mathbb Z}(-1)^{bl}
                           P_a(z-2\pi i l\tau),
```


apart from the constant squared momentum in the ordinary Fock case. Indeed for positive real part, $`P_a(z)=\sum_{r>0,\ r\in\mathbb Z+a/2}r e^{-rz}`$. Sum the images on either side in $`0<\Re z<2\pi\Im\tau`$. For each $`r`$ one gets


```math
r\,\frac{e^{-rz}+(-1)^b q^r e^{rz}}{1-(-1)^b q^r},
```


the geometric occupation sum for the two ordered modes. The expansion near zero agrees with the local even iterate defining $`K`$ by ordinary or twisted associativity, with the square root at $`e^z=1`$ chosen continuously from $`z=0`$. For this step see [Doyon, Lepowsky and Milas, Theorem 4.7, equation (4.16)](https://arxiv.org/pdf/math/0311151) and the detailed application in [the pole review](HairPoleReview.md). Equivalently subtract the double pole and use the normal-ordered two-current formula with its twisted vacuum correction. The image sum converges normally away from poles. Its spatial multiplier is $`(-1)^a`$ and its time multiplier $`(-1)^b`$, giving the asserted coefficients.

The multiplicity sums cause no additional poles. At fixed absolute nome the ratio between the full oscillator sum and either projected sum is finite and depends only on oscillator type. They are therefore bounded after summing copies by a constant times the convergent full character. The extra squared momenta have magnitude bounded by twice the total lowest energy, by positivity of both commuting energies. This extra polynomial factor is harmless on compact nome disks inside the punctured unit disk. These observations give a convergent germ and meromorphic continuation for the formal trace used above.

Modular inversion exchanges the two pole labels modulo two. The four-by-four sign transform is invertible, so


```math
F_{ab}(-1/\tau)=F_{ba}(\tau).
```


In particular $`F_{01}`$ starts with $`\tfrac12 q^{-1}`$ from the vacuum. Thus $`F_{10}`$ is nonzero, and $`s`$ is a genuine involution.

## The missing current reappears

The inversion of the $`s`$-trace is


```math
F_{00}-F_{01}+F_{10}-F_{11}.
```


Read the four definitions again. This exchanges $`M^+`$ with $`M^-`$, exchanges $`T^+`$ with $`T^-`$, and leaves each momentum character unchanged. Every multiplicity and complementary weight stays in place.

In the new sum the vacuum copy contributes its missing current at weight one. The other copies start at total weight at least two before exchange, and can drop by at most one. Thus the lowest new weight is **exactly one**. This argument works without knowing any multiplicity at higher levels.

By [twisted modularity](https://arxiv.org/pdf/q-alg/9703016) for a holomorphic source the transformed trace is proportional to the unique twisted-module character. The lowest exponent is enough. See [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142). Positivity and type zero now follow. In the reverse cyclic construction the integral part of that module is added to $`V^s`$. The resulting holomorphic theory has currents and every one is in the added summand. Their bracket is fixed and has to vanish since the fixed part has no currents. Thus the currents commute.

[Dong and Mason](https://arxiv.org/pdf/math/0203005#page=3) identify this theory with Leech. The dual involution negates every current. It is lattice inversion up to conjugacy by a character, as in [the sign proof](HairSign.md). Reversing that orbifold recovers $`V`$ and gives the Frenkel–Lepowsky–Meurman Moonshine module. Its full group is the Monster by [Höhn and Seysen](https://arxiv.org/pdf/2508.01037#page=25).

This proof only needs one even oscillator algebra. It requires more than one charge-one stress tensor considered in isolation. Whether a stress tensor can be varied is a relevant extra question.
