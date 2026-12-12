# Two ways to recover the energy operator

[Experiment guide](../TestingTheMonster.md) · [Lattice test](TwoTwistedSpectra.md) · [Rank 32](InversionSigns.md#rank-32)

**Classical proof proposal for human review · 12 December 2026.** AI-generated. The comparison at rank 32 is a research claim from this project. This argument does not assume a lattice or prescribe the central charge.

## The question

Start with a chiral theory without currents. Change its boundary condition by an order-two symmetry. In the corresponding orbifold new currents can appear. How much of the stress tensor can we reconstruct from them? Can two operations that depend on order each recover it completely?

Let $W$ be a strongly rational holomorphic bosonic vertex operator algebra of CFT type, with positive central charge $c$ and $W_1=0$. Take conformal automorphisms $s,t$ of exact order two with $st\ne ts$. Assume strictly positive lowest weights in their unique twisted modules. One can also use the preprint of [Dong, Sun and Wang, Corollary 5.5](https://arxiv.org/pdf/2611.12417#page=16) for positivity. Define

$$
k_s=\dim W(s)_1,\qquad k_t=\dim W(t)_1,\qquad R=\min(k_s,k_t)/c .
$$

The counts use the **full** twisted modules and two separate spatial boundary conditions. No assumption of conjugacy, a particular commutator or joint gauging of a nonabelian group is needed.

**Proposed conclusion.** $R\le1$. Moonshine attains one. If $R>31/32$, then $R=1$, $c=24$, and $W$ is Moonshine. Its full symmetry group is the Monster. For $c\ge40$ one already has $R\le4/5$. These sufficient bounds need not be sharp.

## 1. From boundary conditions to currents

When $k_s=0$ the fraction is zero. Otherwise weight one and half-integer spacing force type zero. Write $U=W^s$. Cyclic orbifold theory gives a holomorphic neighbor $V=U\oplus J$ where $J$ is the integral part of the twisted module. The reverse sign $a$ fixes $U$ and negates $J$. Reversal recovers $W$. In particular $W^-_s$ occurs in the $a$-twisted module of $V$. These are the two isotropic extensions of the same split four-module system. See [van Ekeren, Möller and Scheithauer, Theorems 5.13 and 5.16 and the discussion after it](https://arxiv.org/pdf/1507.08142#page=18).

All currents of $V$ lie in $H=J_1$ since $U_1=0$. A bracket of two is fixed by $a$, hence zero. The invariant current pairing is nondegenerate. Thus $V_1$ is abelian of Lie rank $k_s$. Holomorphicity gives effective central charge $c$, so [Dong and Mason, Theorems 2 and 3](https://arxiv.org/pdf/math/0201318#page=2) give

$$
k_s\le c,\qquad k_s=c\ \Longrightarrow\ V\simeq V_L
$$

for a positive definite even lattice of rank $c$. It is unimodular by holomorphicity and rootless since $V_1$ is abelian. The reverse sign negates its whole current space. Its lift differs from the usual inversion by a lattice character. Conjugating by a square root of that character identifies the lifts. Equality therefore presents $W$ as an inversion orbifold with marked sign $s$. Apply the same reasoning separately to $t$.

## 2. What the fraction measures

For the physical interpretation take a compatible unitary realization of the neighbor, with normalized Hermitian abelian currents $J_i$ having double pole $\delta_{ij}$. Form the free-boson stress tensor

$$
T_s=\frac12\sum_{i=1}^{k_s}:J_i J_i: .
$$

It is fixed by $a$ and so belongs to the common theory $U$. Contracting with each current gives the same weight-one and derivative terms for $T_s$ as for $T$. Thus $T-T_s$ commutes with all the currents, including their quadratic stress. Double contraction gives central charge $k_s$ for $T_s$. In the state inner product,

$$
\|T\|^2=c/2,\qquad
\|T_s\|^2=\langle T,T_s\rangle=k_s/2,\qquad
\frac{|\langle T,T_s\rangle|^2}{\|T\|^2\|T_s\|^2}=\frac{k_s}{c}.
$$

For zero currents put the fraction equal to zero. Thus the best linear prediction of the stress state using quadratic currents has relative squared error $1-k_s/c$. The residual stress is orthogonal to every such quadratic. With a positive metric, zero residual gives equality of operators. This does not require a factorization of the theory.

This gives an operational objective if both measurements must be complete. It supplies no independent law requiring nature to optimize it. The squared overlap is not a fraction of the energy in every state.

## 3. A ceiling without a lattice

For the mathematical bound we do not need unitarity of the reverse twisted sector. The Heisenberg algebra of $H$ splits off its oscillator Fock space in $V$ as a graded vector space. The remaining factor consists of vectors killed by all positive current modes. See [Dong and Mason, §4](https://arxiv.org/pdf/math/0201318#page=9). The sign $a$ negates each creation operator and preserves the remaining factor. Its trace there is bounded in absolute value by the ordinary trace. For $\tau=iu$, $q=e^{-2\pi u}$, $u>0$, the ratio of the inserted and uninserted traces on $V$ satisfies

$$
\left|\frac{Z_a(iu)}{Z_1(iu)}\right|
\le\left(\prod_{m\ge1}\frac{1-q^m}{1+q^m}\right)^{k_s}
=\left(\frac{\eta(iu)^2}{\eta(2iu)}\right)^{k_s}.
$$

As $u$ tends to zero the right side is asymptotic to $(2/u)^{k_s/2}\exp(-\pi k_s/(8u))$. By [modular inversion, EMS Proposition 5.5](https://arxiv.org/pdf/1507.08142#page=13) the left side is asymptotic to $d\exp(-2\pi h_a/u)$, where $h_a,d$ are the lowest weight and its multiplicity in the $a$-twisted module. Comparing exponents gives

$$
h_a\ge k_s/16 .
$$

In particular $k_s>32$ makes $s$ fix every state in $W_2$, since $W^-_s$ sits in that twisted module.

Suppose $k_t\ge2$. Use the currents of the **other** neighbor. For a unit vector $v$ in its complex current space the quadratic stress $\omega_v=v(-1)^2\mathbf1/2$ lies in $W_2$. Its energy operator has the following possible values.

* On $W^t$, ordinary Fock decomposition gives $(v,\lambda)^2/2+\mathbb Z_{\ge0}$ for countably many charges $\lambda$.
* On $W^-_t$, the reverse twist makes this current half-moded. The energies belong to $1/16+\tfrac12\mathbb Z_{\ge0}$. The normal-ordering constant is the one-boson shift in [Dolan, Goddard and Montague, (5.35), (5.44)–(5.45)](https://arxiv.org/pdf/hep-th/9410029#page=33). This calculation uses only this current's oscillator commutator and odd parity. Positive modes lower weight, so ordinary algebraic Fock decomposition for the half-integer modes applies even if the remaining degrees of freedom interact.

Choose $v$ so the lists are disjoint. In a complex orthonormal basis vary real unit coordinates on the sphere. For each nonzero charge the excluded equations $(v,\lambda)^2/2=1/16+j/2$, $j\in\mathbb Z$, have measure zero. The square of a linear form cannot be constant nonzero on the sphere in dimension at least two. Zero charge never collides. If $s$ fixes $W_2$, it fixes this stress and preserves both spectral subspaces, so commutes with $t$. This proves

$$
k_s>32,\quad k_t\ge2 \quad\Longrightarrow\quad st=ts .
$$

Thus for noncommuting operations the smaller count is at most 32.

## 4. The exceptional ranks

The central charge is a positive multiple of eight by holomorphicity. For $c\ge40$ the preceding bound gives $R\le32/40$. At 32, the strict inequality $R>31/32$ requires both counts to be 32. By §1 these give two lattice inversion presentations of the same theory. The lattices could initially be different.

Here we use the [rank-32 overlap proof](InversionSigns.md#rank-32). Each lattice separately has shortest-line Ising pairs spanning the retained weight two, which generates the retained algebra. The [mean-eight argument](InversionSigns.md#the-mean-that-forces-every-line) applies in either presentation to any mixed Ising vector. The [comparison](InversionSigns.md#why-the-signs-commute) takes the original pairs from the first presentation and computes their overlap profiles against the second. It shows that the second sign preserves the first retained algebra and its orthogonal complement. That argument requires neither an isometry between the two lattices nor an automorphism relating the presentations. The signs commute, a contradiction.

At $c=8,16,24$ the same strict inequality requires both counts to equal $c$. By §1 there is a rootless even unimodular lattice. Its theta series is a modular form of weight $c/2$ with constant one. At 8 and 16 the forms are $E_4$ and $E_4^2$, with nonzero root count. At 24 [Leech uniqueness](https://doi.org/10.1007/BF01389796) leaves the Leech lattice, whose inversion orbifold is Moonshine. Its group is the Monster by [Höhn and Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25).

Conversely the two [oddly paired Leech frames](TwoTwistedSpectra.md#attainment-and-scope) have involutive lifts whose commutator is the orbifold sign. Each twisted count is 24. Thus the optimum is attained. For unitarity see [Dong and Lin, Theorem 4.15](https://arxiv.org/pdf/1308.2361#page=27) and [Carpi, Kawahigashi, Longo and Weiner, Theorem 5.21](https://arxiv.org/pdf/1503.01260#page=41) for the action of the finite group.

## What remains open

1. Does the stronger raw bound $\min(k_s,k_t)\le24$ hold for arbitrary noncommuting involutions under these hypotheses? A violation must have both counts between 25 and 32. A large count paired with a small one is a different question.
2. Is there an independent dynamical reason for two complete recoveries? Choosing to demand them is an extra assumption.
3. Can one identify the symmetries and reconstruct the currents in a microscopic model without using the target spectrum to design the answer?

The $31/32$ statement is an exact implication about integer degeneracies and central charge. A noisy estimate above it cannot certify a conformal field theory. The assumptions, including holomorphicity and vanishing currents before gauging, require separate checks.

[Experiments](../TestingTheMonster.md) · [Licenses and reuse](../../LICENSING.md)
