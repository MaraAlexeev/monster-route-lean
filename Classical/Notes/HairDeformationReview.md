# Independent review of the affine deformation and its fixed algebra

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private mathematical review of [HairNonunitary](HairNonunitary.md) and [HairZeroCurrents](HairZeroCurrents.md), checked against Carpi and Codogni, arXiv:2605.26972v1.

**Verdict.** Both proofs pass. I found no unjustified step affecting either result. The pair with six currents disproves Conjecture 1.3 as printed. Removing the currents preserves the counterexample, and the fourth tensor powers disprove it at central charge 24 with weight one zero. In each pair exactly one endpoint admits a unitary structure. All hypotheses of Question 9.4 hold, so its answer in the stated generality is **no**. The same obstruction works at every integer central charge at least six. I give the two strengthenings and the limits below.

## What the original statements require

- [Conjecture 1.3, p. 6](https://arxiv.org/pdf/2605.26972v1#page=6) assumes self-duality and CFT type on both sides. The following paragraph explicitly contemplates adding unitarity or holomorphicity on at least one side. Adding unitarity on one side fails here.
- [Sections 2.1–2.2, pp. 12–15](https://arxiv.org/pdf/2605.26972v1#page=12) use self-duality for an isomorphism to the restricted contragredient as a module. A nondegenerate invariant bilinear form witnesses it. Regularity is an additional condition. Finite-dimensional grades matter for identifying the restricted dual. No irreducible-module classification is needed.
- [Definitions 3.1–3.2, pp. 17–18](https://arxiv.org/pdf/2605.26972v1#page=17) use the normalized **bilinear** form, including at a unitary input. They pair two copies of each basis index. Neither a complex conjugate nor an uncontracted external state enters. Their definition of genus zero gives 1.
- [Question 9.4, p. 49](https://arxiv.org/pdf/2605.26972v1#page=49) asks for a bound depending on the common positive integer central charge, with equality through that genus in some channel. Take $`i=0`$, explicitly permitted on p. 18. If one insists on a separating channel, $`i=1`$ works for every $`g\ge 2`$ and every other channel agrees wherever defined. Even an ineffective finite bound fails. The holomorphic Moonshine specialization occurs in the sentence **after** the question.

## Vacuum representation and form

The affine cocycle is valid because $`b([u,v],w)`$ is alternating. The induced vacuum module has free ordered negative-mode monomials by PBW, with finite-dimensional energy grades. Its current fields are restricted on every state, local, translation covariant and creative, and the negative products span. These facts give the universal affine vertex algebra by reconstruction even for this nonreductive Lie algebra.

I checked the potentially problematic Sugawara correction directly. In $`x_j(0)\omega`$ the extra term is an alternating sum of symmetric $`y_k(-1)y_i(-1)`$. For positive $`m`$, the new term in $`x_j(m)\omega`$ contains $`y_k(m-1)`$ acting on a $`y`$, hence vanishes. Thus for any current $`u`$ only $`u(1)\omega=u`$ survives among nonnegative modes. Skew symmetry gives the primary singular part with simple pole $`Du`$. The resulting relation $`[L_m,u(n)]=-n u(m+n)`$ proves the two grading and translation identities on the generating monomials. Acting on $`\omega`$ gives $`L_1\omega=0`$, $`L_2\omega=3\mathbf1`$, and zero above that. The Virasoro commutator now follows with central charge six. No semisimplicity hypothesis on the finite Lie algebra has entered.

The form argument has no circularity. The criterion on p. 12 gives existence and uniqueness after normalization from CFT type and $`L_1V_1=0`$, before simplicity. Equation (16) gives $`u(m)^T=-u(-m)`$, so the weight-one restriction is $`-b`$. Each Gram entry is obtained by transposing the first word and taking the vacuum component. All commutations are polynomial in $`t`$, including reorderings of two negative modes. The same holds for arbitrary fixed state modes by induction using the two halves of normal ordering. At a fixed coefficient the rightmost operator in each tail eventually has strictly negative target weight. This cutoff is independent of $`t`$.

For the map from parameter $`t`$ to $`s^3t`$, the target bracket of two scaled $`x`$'s has factor $`s^{-2}s^3t=st`$, exactly the scale on the source bracket. The central term and $`\omega`$ are preserved. Hence for each grade the vanishing locus of the Gram determinant on $`\mathbb C^\times`$ is empty or the entire punctured line. The second possibility contradicts the nonzero oscillator determinant at zero. This argument is per grade, so it never needs to choose a parameter outside infinitely many exceptional sets. Each determinant is in fact a nonzero constant. In particular the inverse forms extend through zero. The graded nondegenerate form gives self-duality. Simplicity follows either by transposing a testing monomial onto a homogeneous ideal vector, yielding a nonzero vacuum multiple, or directly from the CFT-type criterion on p. 14.

The two current algebras differ intrinsically by the weight-one Lie product. The unpaired coefficient in HairNonunitary also has the indicated positive sign, since it uses the positive current commutator directly.

## Why all the closed coefficients agree

In any common basis, the double insertion in degree $`h`$ uses the tensor with coefficient matrix $`G_h(t)^{-1}`$. Indeed if $`C^T G_h C=I`$ then $`CC^T=G_h^{-1}`$. There is no need to choose $`C`$ algebraically in the parameter. After fixing all sewing powers and all independent insertion exponents, the expression has only finitely many summands. In a separating channel the additional sum is the very same tensor distributed over two vacuum coefficients. Each resulting scalar is regular at zero. The isomorphisms preserve the normalized form and therefore each scalar is constant away from zero. Its value at zero agrees. This checks the full formal series in the paper's variables without any analytic continuation or simultaneous convergence.

The order-three transformation preserves both the bracket and the form since $`\zeta^2=\zeta^{-1}`$. The fixed space has the same monomial subbasis for every $`t`$. On each grade averaging sends any partner of a nonzero fixed vector to a fixed partner with the same nonzero pairing. Consequently the restriction of the invariant form remains nondegenerate and normalized. CFT type, simplicity, self-duality, the coefficient argument and the isomorphisms on the punctured line all pass to the fixed algebra $`U_t`$. No twisted module is involved.

## Independent rank calculation

I use $`a_{(0)}`$ for the coefficient of $`z^{-1}`$, as in the drafts. For weight two this raises weight by one. Calling it the simple-pole product throughout would avoid a convention trap.

There are no fixed single letters. In weight two only mixed pairs survive, giving the nine $`A_{ij}`$. The weight-three fixed space has 38 basis vectors. There are 18 mixed derivative states and two sets of ten pure cubics. Suppressing the vacuum, set

```math
P_{ij}=x_i(-2)y_j(-1),\qquad Q_{ij}=x_i(-1)y_j(-2),\qquad
 C_{mjl}=y_m(-1)y_j(-1)y_l(-1).
```

Compute directly in modes, avoiding any assumption that free-field Wick contractions apply in the deformed algebra. On $`A_{kl}`$ the simple-pole operator is

```math
\sum_{r<0}x_i(r)y_j(-1-r)+
 \sum_{r\ge0}y_j(-1-r)x_i(r).
```

In the first sum only $`r=-2`$ contributes. In the second only $`r=0,1`$ contribute, since the possible extra $`y_m(r-1)`$ at positive $`r`$ kills $`y_l(-1)\mathbf1`$. It follows that

```math
(A_{ij})_{(0)}A_{kl}
 =\delta_{jk}P_{il}+\delta_{il}Q_{kj}
   +t\sum_m\epsilon_{ikm}C_{mjl}.
```

The projection onto $`P,Q`$ spans all twelve off-diagonal vectors individually and the nine sums $`P_{ii}+Q_{jj}`$. The sums span the five-dimensional hyperplane where the two diagonal coefficient totals agree. This gives rank 17 at zero.

For $`t\ne0`$ all ten pure $`y`$-cubics occur **alone**, as can be checked without the group action. For a cube $`y_a^3`$ choose $`m=j=l=a`$ and $`i,k`$ complementary. For $`y_a^2 y_b`$ with $`a\ne b`$, choose $`m=j=a,\ l=k=b`$ and $`i`$ the remaining index. For $`y_1y_2y_3`$ take $`i=j=1,\ k=l=2,\ m=3`$. Both Kronecker deltas vanish in each case and the alternating coefficient is a sign. There are no other output directions in the formula. The rank is exactly 27. As a separate arithmetic check, fraction-free elimination on the 81 columns of this formula at $`t=0,1`$ gave 17 and 27.

Write $`W(V)`$ for the span of the simple-pole products of weight-two pairs. It is intrinsic. For CFT-type factors $`V,D`$ with weight one zero, weights two and three of $`V\otimes D`$ split as sums of the individual spaces, and mixed simple poles vanish by creation. Thus

```math
W(V\otimes D)=W(V)\oplus W(D).
```

This argument does not assume that an isomorphism preserves each tensor factor. In the fourth powers the ranks are **68 and 108**. Both have weight-two dimension 36. The construction is $`U_t^{\otimes4}`$, equivalently invariants under four independent copies of the cyclic group. A single diagonal fixed group would leave additional mixed weight-two states. The product form is normalized, invariant and nondegenerate. The closed series multiply, either by the tensor basis and summing all splits of each sewing degree, or by direct specialization on the common product basis.

## Exactly one unitary endpoint, including after passing to invariants

At $`t=0`$ take the antilinear involution $`\theta x_i=-y_i,\ \theta y_i=-x_i`$. It preserves the current relations, vacuum and conformal vector and commutes with the order-three action by antilinearity. The form $`B_0(\theta u,v)`$ is the positive Fock form. Occupation monomials are orthogonal with positive factors $`n^r r!`$. Restriction and tensor products preserve positivity.

For the deformed current algebra the skew square-zero argument works **on weight one**. I would specify the restriction, since a square-zero action on generators need not square to zero on their products. The fixed algebra requires its own argument if claiming exactly one unitary endpoint. Nonunitarity of an ambient VOA alone would be insufficient.

Here is that argument. In any unitary structure as in [§12.1, pp. 54–55](https://arxiv.org/pdf/2605.26972v1#page=54), the PCT operator preserves $`W(V)`$. Consequently the normalized invariant bilinear form restricts nondegenerately there, since a nonzero $`w`$ pairs positively with $`\theta w`$. But

```math
0\ne y_3(-1)^3\mathbf1\ \in\ W(U_t)\cap W(U_t)^\perp
 \qquad(t\ne0).
```

Indeed the explicit product puts this vector in the span. Transposing its three factors produces three $`y_3(1)`$'s, which can only contract $`x_3(-1)`$'s. Every displayed output has at most one $`x`$. This contradiction rules out **any** unitary structure on the deformed fixed algebra. The witness in a single factor works in every tensor power by the direct sum formula and orthogonality of positive weights to vacuum. There is no conflict with results requiring both inputs unitary. For precision, the paper's Theorem 1.4 itself identifies partition subalgebras and module structures, with a separate uniqueness condition in the ensuing consequence.

## Scope and an extension of Question 9.4

For any integer $`c>6`$, tensor each $`U_t`$ with the same simple unitary Virasoro vacuum VOA $`L(c-6,0)`$, unitary by the standard $`c'\ge1`$ result recalled on [p. 55](https://arxiv.org/pdf/2605.26972v1#page=55). Its weight one is zero. Its contribution to the intrinsic rank is identical on both sides. The two ranks still differ by ten. The same radical witness still excludes unitarity on the deformed side, and all closed series still agree. Together with $`c=6`$ this disproves the proposed bound separately at **every integer $`c\ge6`$**, even requiring weight one zero and one unitary input. No conclusion for smaller charges follows from this argument.

One can exclude regularity directly in all examples. In the ambient affine PBW basis, a mode product of two words has length at most the sum of the word lengths. This follows first for a current by commuting modes, then for a word by the iterated normal-product formula. For homogeneous $`a,b`$, every term of $`a_{(-2)}b`$ therefore has length at most $`\mathrm{wt}(a)+\mathrm{wt}(b)`$, strictly below its output weight. The maximal-length states $`y_3(-1)^{3d}\mathbf1`$ survive modulo $`C_2`$ in infinitely many weights, also in $`U_t`$ by inclusion. Tensoring preserves this obstruction. Indeed the $`(-2)`$-product in a tensor product sums over mode indices adding to $`-3`$, so one index is at most $`-2`$ and its factor lies in $`C_2`$ by translation. The quotient thus surjects onto the tensor product of the factor quotients, where the vacuum survives. Regularity implies $`C_2`$-cofiniteness by [p. 15](https://arxiv.org/pdf/2605.26972v1#page=15). These examples leave the holomorphic and Moonshine questions open.

## Literature and presentation

- The precise nonabelian current relations already appear in Aldi and Heluani, [*Dilogarithms, OPE and twisted T-duality*, p. 6, equation (1.18)](https://arxiv.org/pdf/1105.4280#page=6), with $`\beta_i=x_i,\ \alpha^i=y_i`$. Their larger space of states is a separate construction. Cite them for the currents.
- Linshaw, [*Invariant subalgebras of affine vertex algebras*, pp. 2–3](https://arxiv.org/pdf/1011.2281#page=2), explicitly passes to Heisenberg using the reciprocal parameter and treats fixed algebras as well. The isomorphism of all nonzero fibers here is an extra special feature. For historical context on the stress tensor see Figueroa-O'Farrill and Stanciu, [*Nonsemisimple Sugawara Constructions*](https://arxiv.org/abs/hep-th/9402035).
- I searched public literature by the authors, arXiv identifier, reconstruction question, and all-genus equality terminology. I found precedents for the ingredients above and no matching resolution of this reconstruction question. This limited search cannot establish priority.

I recommend stating Question 9.4 explicitly, giving the two-line normal-order calculation, and including the intrinsic radical witness. Distinguish the formal VOA statement from assertions about complete modular-invariant CFTs. These are refinements to a valid counterexample.
