# Two different simple VOAs with the same partition functions in every genus

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

See the [independent check](HairDeformationReview.md), the [version without weight-one states](HairZeroCurrents.md) and the [positive result for a regular unitary reference](HairInner.md). The current relations themselves occur in [Aldi and Heluani, equation (1.18)](https://arxiv.org/pdf/1105.4280#page=6).

Private mathematical argument for review. The numbering is that of [Carpi and Codogni, arXiv:2605.26972v1](https://arxiv.org/pdf/2605.26972v1). No priority claim is intended.

**Counterexample to [Conjecture 1.3](https://arxiv.org/pdf/2605.26972v1#page=6).** The rank-six Heisenberg VOA and a simple affine VOA with two-step nilpotent weight-one Lie algebra have identical formal $`Z_g`$ for every $`g`$. They even have identical $`Z_{g,i}`$ for every separating channel of [Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17). Both are self-dual of CFT type, with central charge six. The Heisenberg endpoint is unitary.

In [§2.2, pp. 14–15](https://arxiv.org/pdf/2605.26972v1#page=14), self-duality means equivalence of the adjoint module to its restricted contragredient. A nondegenerate invariant bilinear form suffices. Regularity is a separate condition in the definition of strong rationality. The argument below concerns the formal conjecture, with no claim about reconstruction in the holomorphic class.

## 1. A family with a common basis

For $`t\in\mathbb C`$ take a Lie algebra $`\mathfrak g_t`$ on $`x_1,x_2,x_3,y_1,y_2,y_3`$ with

```math
[x_i,x_j]_t=t\sum_k\epsilon_{ijk}y_k,\qquad [y_i,\mathfrak g_t]_t=0,
\qquad \epsilon_{123}=1
```

and $`\epsilon`$ alternating. The symmetric metric $`b`$ pairs $`x_i`$ with $`y_j`$ by $`\delta_{ij}`$ and vanishes on both triples separately. Jacobi follows from centrality of every bracket. Invariance follows from alternation of $`b([u,v]_t,w)`$.

Take the universal affine vacuum vertex algebra $`A_t`$ with current relations

```math
[u(m),v(n)]=[u,v]_t(m+n)+m\delta_{m+n,0}b(u,v)\operatorname{id}.
```

Here $`Y(u,z)=\sum_m u(m)z^{-m-1}`$, identifying $`u`$ with $`u(-1)\mathbf1`$. Induce from the vacuum killed by all nonnegative modes, taking central level one. The usual affine construction works for any metric Lie algebra. Indeed the fields are local of order at most two, creative and translation covariant for $`[D,u(m)]=-m u(m-1)`$, $`D\mathbf1=0`$. This derivation respects the displayed relations and vacuum conditions. The fields generate by induction, so the vertex algebra reconstruction theorem applies.

The affine deformation to a Heisenberg algebra has a direct precedent in [Linshaw, *Invariant subalgebras of affine vertex algebras*, pp. 2–3](https://arxiv.org/pdf/1011.2281#page=2), with $`t=1/\kappa`$ in his rescaled current relations. The special feature used here is that all nonzero parameters give the same conformal VOA, as checked below. The partition-function argument is supplied here independently.

PBW gives one common ordered monomial basis in negative modes, with $`u(-n)`$ contributing degree $`n`$. Each degree is finite and degree zero is the vacuum line. In these coordinates **every fixed mode of a fixed basis state on a fixed basis vector is polynomial in $`t`$**. For currents commute through the monomial and straighten. For general states use

```math
Y(u(-n)v,z)=\,:\!\frac{\partial^{n-1}Y(u,z)}{(n-1)!}Y(v,z)\!:\quad(n\ge1).
```

Induction gives the degree shift $`\deg a-m-1`$ of $`a_{(m)}`$ and polynomiality together. In each of the two halves of the normal product the right operator eventually lowers degree below zero, uniformly in $`t`$. Thus each requested coefficient uses finite sums.

## 2. Check the conformal structure directly

Put

```math
\omega=\sum_i x_i(-1)y_i(-1)\mathbf1,\qquad L_m=\omega_{(m+1)}.
```

For every current $`u`$, $`u(0)\omega=0`$, $`u(1)\omega=u`$ and $`u(n)\omega=0`$ for $`n\ge2`$. For $`x_j`$ the possible extra zero-mode term is $`t\sum_{i,k}\epsilon_{jik} y_k(-1)y_i(-1)\mathbf1=0`$. For positive modes the bracket term has a nonnegative $`y`$ mode commuting with the remaining $`y`$ and killing vacuum. Only central contractions at mode one survive. The computation for $`y_j`$ uses just the central term.

By skew symmetry $`\omega_{(0)}u=Du`$, $`\omega_{(1)}u=u`$ and $`\omega_{(n)}u=0`$ for $`n\ge2`$. Thus the mode commutator gives

```math
[L_m,u(n)]=-n u(m+n).
```

Hence $`L_{-1}=D`$ and $`L_0`$ is the PBW degree on the whole generated space, by their actions on the vacuum. Applying the commutator to $`\omega`$ gives

```math
L_1\omega=0,\qquad L_2\omega=3\mathbf1,\qquad L_m\omega=0\quad(m>2).
```

Together with $`L_0\omega=2\omega`$ and $`L_{-1}\omega=D\omega`$, these singular products give the Virasoro relations with $`c=6`$. In particular $`A_t`$ is a VOA of CFT type, with all weight-one states primary.

For $`s\ne0`$ the map

```math
x_i\longmapsto s^{-1}x_i,\qquad y_i\longmapsto s y_i
```

is a metric Lie isomorphism $`\mathfrak g_t\to\mathfrak g_{s^3t}`$. It respects the current relations and preserves $`\omega`$, giving a VOA isomorphism. Thus all nonzero parameters are isomorphic over $`\mathbb C`$.

## 3. Why the universal vacuum representations stay simple and self-dual

Since $`L_1(A_t)_1=0`$, the invariant-form criterion recalled in [§2.1, p. 12](https://arxiv.org/pdf/2605.26972v1#page=12) gives a unique normalized invariant symmetric bilinear form $`B_t`$ even before proving simplicity. Distinct degrees are orthogonal. For currents the transpose is

```math
u(m)^{\mathsf T}=-u(-m).
```

In particular $`B_t`$ on weight one is $`-b`$. Moving each negative mode in the left PBW word across the pairing and then projecting to vacuum on the right proves polynomiality of every entry of every grade Gram matrix $`G_h(t)`$.

At zero the oscillator representation has nondegenerate form in every grade. For example, in $`b`$-orthonormal current coordinates the occupations are orthogonal, with nonzero factors $`(-n)^r r!`$ for multiplicity $`r`$ of a creation mode of frequency $`n`$. For each fixed $`h`$, if $`\det G_h(t)`$ vanished anywhere away from zero, it would vanish throughout $`\mathbb C^\times`$ by the isomorphisms and uniqueness of the normalized form. Polynomiality would force vanishing at zero too. Thus it never vanishes, so is even a nonzero constant. The argument applies separately to every $`h`$, with **no exceptional levels and no simple quotient to take** at the chosen normalization.

This gives self-duality. For simplicity, pair any nonzero homogeneous vector with a PBW monomial of the same degree giving a nonzero pairing. The transposed word sends the vector to a nonzero vacuum multiple. Any nonzero ideal contains such a homogeneous vector by $`L_0`$-stability, hence contains vacuum.

## 4. All the formal coefficients survive specialization

In any degree $`h`$ replace the sum of orthonormal pairs by the inverse-form tensor

```math
\sum_{\alpha,\beta}(G_h(t)^{-1})_{\alpha\beta}
\,v_\alpha\otimes v_\beta
```

in the PBW basis of that degree. This is exactly the same tensor, independently of how an orthonormal basis varies. Its coefficients are polynomial by §3. Fix every sewing degree and every insertion-variable exponent in Definition 3.2. The resulting scalar in $`Z_g`$ uses finitely many such tensors, finitely many fixed modes, and the vacuum projection $`B_t(\mathbf1,-)`$. Each is polynomial. The same reasoning covers $`Z_{g,i}`$, where one more inverse-form tensor connects two separate vacuum coefficients. The genus-zero constant is automatic.

Each scalar is invariant under VOA isomorphism, hence constant on $`\mathbb C^\times`$. Its polynomial value at zero equals this constant. This proves the claimed equalities coefficient by coefficient, including all descendants, with no analytic sewing assumption.

Yet the intrinsic product $`u_{(0)}v`$ in weight one is zero at $`t=0`$ and $`x_{1\,(0)}x_2=y_3`$ at $`t=1`$. Thus the VOAs are inequivalent. Already an uncontracted three-current vacuum coefficient detects the difference, since

```math
\operatorname{pr}_0\,x_3(1)x_1(0)x_2(-1)\mathbf1=t\mathbf1 .
```

The obstruction is visible on weight one. The complex orthogonal group takes the nonzero bracket tensor arbitrarily close to zero by the displayed scaling. Fully paired data remain constant even through this orbit boundary because all inverse forms stay regular. The Heisenberg VOA admits the standard positive Fock structure. The nonabelian example cannot be unitary. Indeed on a PCT-fixed real weight-one space adjoint zero modes would be skew for a positive inner product. Here each squares to zero, so must vanish, impossible on complexification. This is consistent with reconstruction for two unitary inputs and with the finite-stabilizer argument at Moonshine. The Heisenberg reference has continuous symmetry.
