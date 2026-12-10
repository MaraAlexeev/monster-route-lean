# Independent check of the extremal inclusion

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** The claim holds for ordinary complex VOAs with their specified conformal vectors. The ordinary limit exists, so either extremum of subsequential limits gives the same problem. Its maximum is $`1/2`$. Among maximizers the least central charge is $`24`$, and at that charge the unique pair is $`V_\Lambda^+\subset V_\Lambda`$. The two proper extensions over this base are $`V_\Lambda`$ and $`V^\natural`$.

One qualification matters. Finite and continuous describe the **full** automorphism groups of the resulting VOAs. The groups fixing the embedded base pointwise are **both** cyclic of order two. Also, uniqueness refers to the joint optimum. Maximizing the ratio alone leaves higher-charge examples, such as inversion on the lattice VOA of $`\Lambda\oplus\Lambda`$.

I worked from the statement and public literature without consulting the existing manuscript or reviews.

## Why the coefficient ratio converges

Write $`A=\pi^2c/6>0`$. For $`X=U,V`$, let $`F_X(q)=\sum_{n\ge0}\dim X_n q^n`$ and write $`s_X=S^X_{00}`$. By Zhu modularity and the vacuum column of the modular matrix, $`s_X`$ is nonzero and positive. Indeed the entry is nonzero by the modular tensor theorem and its sign follows on the positive real axis below. For the holomorphic theory $`s_V=1`$, also immediate from the scalar inversion relation at $`\tau=i`$.

Put $`\tau=iz/(2\pi)`$ with $`\Re z>0`$. On each fixed cone $`|\Im z|\le D\Re z`$ the transformed nome has absolute value $`\exp(-4\pi^2\Re(1/z))`$, tending uniformly to zero as $`z\to0`$. The shared conformal vector fixes the same $`c`$ throughout. Applying inversion to the vector of normalized characters, then removing the vacuum shift, gives

```math
F_X(e^{-z})=e^{-cz/24}e^{A/z}
\big(s_X+O(e^{-\delta_X\Re(1/z)})\big)
```

for some $`\delta_X>0`$. There are finitely many convergent characters. The gap comes from positive nonvacuum lowest weights and the gap above the vacuum inside $`X`$. Thus on the real ray the leading term is $`s_Xe^{A/t}`$, and throughout every such cone the required bound is $`O_D(e^{A/|z|})`$. Convergence on $`|q|<1`$ follows from the same character theory.

For monotonicity remove the coefficient at zero, which changes neither estimate. Translation $`L_{-1}`$ is injective at weight $`n>0`$. If $`v\ne0`$ there, choose $`k\le n`$ maximal with $`L_1^kv\ne0`$. Then

```math
L_1^{k+1}L_{-1}v=(k+1)(2n-k)L_1^kv\ne0.
```

Hence $`F_X-1`$ has nonnegative weakly increasing coefficients, even when $`X_1=0`$. [Bringmann, Jennings-Shaffer and Mahlburg, Theorem 1.1](https://arxiv.org/abs/1910.03036) now gives

```math
\dim X_n\sim s_X\,\frac{A^{1/4}}{2\sqrt\pi\,n^{3/4}}e^{2\sqrt{An}}.
```

The denominator is eventually positive. The coefficient ratio tends to $`s_U/s_V`$, exactly the radial ratio. A radial estimate alone would already give the upper bound on the liminf by positive averaging, but would leave a gap for limsup.

## The equality case forces an involution

Restriction to the full conformal subalgebra decomposes $`V`$ as a finite direct sum $`\bigoplus_i m_iM_i`$ of simple $`U`$-modules. Rationality gives the decomposition, there are finitely many simple types, and common $`L_0`$ and finite weight spaces bound each multiplicity by looking at its bottom grade. CFT type gives $`m_0=1`$. The weight-one assumptions force at least one more summand.

By [Dong, Jiao and Xu, Lemmas 4.2 and 4.14 and Proposition 4.17](https://arxiv.org/abs/1201.2738), under exactly the positivity and strong rationality in the question, radial character ratios $`d_i=S^U_{i0}/S^U_{00}`$ are at least one, with equality precisely for invertible simples. Consequently

```math
\lim_n\frac{\dim U_n}{\dim V_n}
=\frac1{\sum_i m_i d_i}\le\frac12.
```

Equality forces $`V=U\oplus J`$ with $`J`$ invertible and nontrivial. Self-contragredience of $`V`$ restricts to $`U`$ and gives $`J'\simeq J`$, so $`J\boxtimes J=U`$. Projection of the product to any summand is an intertwiner. Thus changing sign on $`J`$ gives an involution $`\sigma`$ with fixed algebra exactly $`U`$. As $`\sigma=-1`$ on $`V_1`$, every bracket of weight-one vectors is fixed and therefore zero. In particular $`V_1`$ is nonzero abelian.

## Least charge and identification of the pair

The scalar modular laws give $`8\mid c`$ since $`S=1`$, $`T=e^{-2\pi i c/24}`$ and $`(ST)^3=S^2`$. [Dong and Mason, Theorems 1–3](https://arxiv.org/abs/math/0203005) exclude charges 8 and 16, whose lattice theories have nonabelian weight one. At 24 their abelian nonzero case gives the Leech lattice VOA.

On this rootless lattice the full weight-one space is the Heisenberg space. Fix a standard inversion lift $`\theta`$. Then $`\sigma\theta^{-1}`$ fixes the Heisenberg space pointwise. It preserves each momentum space and acts by a scalar on its one-dimensional highest line, hence on the whole oscillator space above it. Nonzero leading lattice products make these scalars a character $`t`$ of $`\Lambda`$. Conversely all such characters act. Inversion conjugates $`t`$ to $`t^{-1}`$ and every character has a square root $`b`$. Thus $`t\theta=b\theta b^{-1}`$. This identifies the **embedded pair** up to isomorphism. See also [Dong and Nagatomo on lattice automorphisms](https://arxiv.org/abs/math/9808088).

For attainment use the standard holomorphic Leech theory and its inversion lift. Its fixed weight one is zero. The inversion-twisted space has bottom $`24/16=3/2`$ by the [Frenkel–Lepowsky–Meurman construction](https://shop.elsevier.com/books/vertex-operator-algebras-and-the-monster/frenkel/978-0-12-267065-7). The cyclic fixed-point and module theorems of [van Ekeren, Möller and Scheithauer, Theorems 5.1, 5.2 and 5.13](https://arxiv.org/abs/1507.08142) give strong rationality and exhaust the simples using the ordinary and twisted sectors. Positivity follows immediately. The twist has type zero since $`4(3/2)\equiv0\bmod 2`$. The fusion group is $`\mathbb F_2^2`$ with conformal weights $`ij/2\bmod1`$. In particular the odd untwisted summand is invertible, giving the asserted ratio. The same check works at rank 48 with twisted bottom 3.

## Why there are exactly two proper extensions over the fixed base

Let $`W`$ be any simple CFT-type conformal VOA extension. The finite decomposition argument applies to $`W`$ with no assumption of its rationality or self-duality. Besides one vacuum copy, only $`J=(0,1)`$ and $`K=(1,0)`$ can occur. The fourth simple has half-integral weights.

Recall the elementary nonvanishing fact for simple VOAs. For fixed nonzero $`a`$, vectors $`b`$ with $`Y(a,x)b=0`$ form a submodule. Locality gives $`(x-z)^N Y(a,x)Y(u,z)b=0`$, and the factor cancels in the iterated Laurent series space. Taking coefficients proves stability. Creation excludes the vacuum, so the submodule is zero.

Both $`J`$ and $`K`$ cannot occur together. Their product could only land in the forbidden fourth module. Neither can have multiplicity above one. For either type $`P`$, all products of its copies land in the single vacuum copy. Fix one copy in the first slot. Varying the embedding $`P\to W`$ in the second slot gives a linear map into the one-dimensional space of intertwiners of type $`U`$ from $`P,P`$. A nonzero kernel element contradicts nonvanishing. This proves the multiplicity bound without assuming a classification of arbitrary extensions.

On $`U\oplus P`$, after choosing a module identification over $`U`$, the only undetermined product is $`P,P`$. The mixed products are fixed by the module action and skew symmetry. Two nonzero normalizations of $`P,P`$ differ by a scalar absorbed by a square root on $`P`$, fixing $`U`$ pointwise. Both possibilities exist by the lattice and FLM constructions, the latter adjoining the integral part of the twisted module. They differ already at weight one.

The lattice extension contains the character torus $`(\mathbb C^\times)^{24}`$ in its full symmetry group. The full symmetry theorem for FLM Moonshine identifies its group with the finite Monster. This last identification is an imported result, for which see also [Höhn and Seysen](https://arxiv.org/abs/2508.01037). For either extension Schur's lemma and its nonzero square product leave precisely the two signs over the identity of $`U`$.

This argument uses neither a classification of all charge-24 VOAs nor any uniqueness conjecture for Moonshine. The integral grading of ordinary VOA extensions matters. Allowing super extensions would require a separate statement.
