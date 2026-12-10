# Reconstruction can fail even with no weight-one states

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

See the [independent verification](HairDeformationReview.md), including the proof that the deformed fixed algebra admits no unitary structure. Its product image contains a nonzero vector orthogonal to that whole image. The review also explains how to get examples at every integer central charge at least six. Thus [Question 9.4](https://arxiv.org/pdf/2605.26972v1#page=49), asking for a computable genus cutoff at fixed charge, has a negative answer in the stated generality. The [comparison with Moonshine](HairFiniteGenus.md) is a separate positive case.

Private proposed counterexample. The assertion tested is [Carpi–Codogni, Conjecture 1.3](https://arxiv.org/pdf/2605.26972v1#page=6), with **self-dual** in their sense of a nondegenerate invariant bilinear form. In that generality there is a deformation invisible to every formal partition function. It survives removing weight one and setting the central charge to 24. It does not give two holomorphic theories, two unitary theories or an alternative Moonshine module.

## A family with six currents

Use three letters $`x_i`$ and three $`y_i`$ paired by $`b(x_i,y_j)=\delta_{ij}`$. All same-kind pairings vanish. With $`\epsilon_{123}=1`$ alternating, set


```math
[x_i,x_j]_t=t\sum_k\epsilon_{ijk}y_k,\qquad [y_i,-]_t=0.
```


The bracket is two-step nilpotent. Cyclic invariance of the alternating tensor gives invariance of $`b`$. Take the universal affine vacuum vertex algebra $`A_t`$ with central term $`m b(a,b')\delta_{m,-n}`$ in $`[a(m),b'(n)]`$. Use the conformal vector $`\omega=\sum_i x_i(-1)y_i(-1)\mathbf1`$. See [the current calculation](HairNonunitary.md) for the conformal and self-duality checks. In particular all six letters are primary of weight one, the central charge is six, and the vacuum module has the same ordered monomial basis at every $`t`$. Its normalized invariant form is nondegenerate on every grade and all finite mode operations in that basis are polynomial in $`t`$.

For $`t\ne0`$ the map to $`A_1`$ scaling $`x_i`$ by $`a`$, $`y_i`$ by $`a^{-1}`$, where $`a^3=t`$, is an isomorphism preserving $`\omega`$. At zero the theory is the rank-six Heisenberg VOA, which admits a positive unitary structure. The bracket on weight one distinguishes $`A_0`$ and $`A_1`$.

## Remove weight one

Fix a primitive cube root $`\zeta`$. The transformation $`s:x_i\mapsto\zeta x_i,\ y_i\mapsto\zeta^{-1}y_i`$ is an order-three automorphism in every fiber. Set $`U_t=A_t^{\langle s\rangle}`$, meaning the invariant subalgebra alone. We do not add twisted sectors. It contains $`\omega`$, has vacuum line in degree zero and has no weight one. Its invariant form is nondegenerate. A fixed vector pairs with the average of any test vector just as it pairs with the test vector itself. Thus a fixed vector in the restricted radical would be in the full radical. This also implies simplicity since a proper ideal misses the vacuum and, by invariance, is orthogonal to the algebra generated from the vacuum by its own fields.

The invariant ordered monomials form the same sublist in every fiber. The scaling intertwines $`s`$, so all nonzero fibers are isomorphic. Every coefficient of every formal partition function of $`U_t`$ is regular at zero. To see this use the fixed monomial bases. In place of a sum over an orthonormal basis and its copy, use the inverse Gram matrix on each pair. Each matrix is invertible at zero, and at fixed field powers all mode products are finite. The coefficient is constant for $`t\ne0`$, hence takes the same value at zero. This reasoning works also for the variants with a separating channel. No limiting interchange in genus is involved.

## An intrinsic distinction inside the invariant algebra

The fixed weight-two space has precisely the nine states


```math
A_{ij}=x_i(-1)y_j(-1)\mathbf1 .
```


Consider the rank of the linear map


```math
U_{t,2}\otimes U_{t,2}\longrightarrow U_{t,3},
 \qquad u\otimes v\longmapsto u_{(0)}v .
```


Every VOA isomorphism preserves this rank.

Give a monomial the auxiliary integer degree counting its $`x`$ letters minus its $`y`$ letters. In the Heisenberg fiber the image of the map lies in degree zero. In the deformed fiber its projection onto degree zero is exactly the same map in the common monomial bases. Indeed a central contraction removes one letter of each kind. Every use of the new bracket replaces two $`x`$ letters by one $`y`$ letter and lowers degree by three. This also counts the commutations used to put the answer in basis order. No term can raise degree.

Yet one pair whose product vanishes in the Heisenberg theory has


```math
(A_{13})_{(0)} A_{23}
                      =t\,y_3(-1)^3\mathbf1 .
```


There is only one singular contraction between the two normal products, from $`x_1`$ with $`x_2`$. Both copies of $`y_3`$ have regular products with these fields and with the resulting $`y_3`$. Thus there are no derivative or higher contraction corrections. The displayed answer is a nonzero vector of degree $`-3`$ for $`t\ne0`$ and belongs to the fixed space. Projecting the image onto degree zero therefore has a nonzero kernel while preserving the old image. The rank strictly increases. This comparison does not require the auxiliary integer degree to be intrinsic.

For a direct count, the degree-zero term is


```math
\delta_{il}x_k(-1)y_j(-2)\mathbf1+
 \delta_{jk}x_i(-2)y_l(-1)\mathbf1
```


on $`(A_{ij},A_{kl})`$. Off-diagonal terms span twelve directions. On the diagonal the sums of one vector from each of two three-element bases span five more. When columns $`j,l`$ and rows $`i,k`$ are varied, the additional cubic term is
$`t\sum_m\epsilon_{ikm}y_m(-1)y_j(-1)y_l(-1)\mathbf1`$.
The kernel of the old map contains $`A_{13}\otimes A_{23}`$ and is stable under simultaneous changes of the $`x`$ basis of determinant one and contragredient changes on the $`y`$ basis. The deformed map respects this action. Hence its image on the kernel contains the cubes of every linear combination of the $`y_i`$, and therefore all ten cubics. The ranks are 17 and 27.

## Central charge 24

Take four tensor copies of $`U_t`$. The central charge is now 24 and weight one is still absent. The same regularity argument gives identical partition functions. Weight two and weight three are each direct sums of the corresponding single-factor spaces. Cross-factor zero-mode products vanish, so the ranks are four times the individual ranks. The pair is still nonisomorphic.

The theory at zero remains unitary. In the rank-six Heisenberg space choose the two isotropic triples to be conjugate with the sign appropriate to the invariant VOA form. Equivalently diagonalize the real orthogonal rotation by $`120`$ degrees in each of three mutually perpendicular real planes. It is a unitary automorphism inducing $`s`$ in an isotropic basis, and its fixed algebra inherits unitarity.

These examples are far from the Moonshine spectrum. In particular the fourfold examples have only 36 weight-two states. Their weight-one gap by itself does not imply holomorphicity. A quick exclusion of holomorphicity uses the ordinary charge-24 character formula, which would give 196884 states in weight two at zero weight-one dimension.

The point for physics is precise. Closed contractions can miss a change to the algebra when the change always lowers a degree. A contraction with no free indices cannot record a strictly downward transition if no operation raises that degree. Positivity in the unitary proof prevents this loss of information. It does not yet require that the recovered algebra be Moonshine.
