# Recovering the ordinary sectors before taking invariants

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private proposed argument for critical review. The issue is to give the formal current count an actual compact Lie bracket without assuming that a coset is rational.*

Let $`V`$ be as in [the charge-one argument](ForceMotion.md). Suppose the full complementary-energy-zero algebra is the compact $`A=X_0^H`$, with $`X_0=V_{A_1}`$ and $`H`$ the icosahedral group. Use the compact identification and the regularity input there. Let $`K=2H`$ be the binary group. Put $`X=X_0\oplus X_1`$, the rank-one weight-lattice abelian intertwining algebra, with $`X_1`$ the spin module. The central involution acts by parity. We use ordinary sectors to mean precisely the simple $`A`$-modules present in $`X`$. No twisted summand is included.

**Claim.** There is a unitary VOA $`W`$ of charge 24, acted on by $`H`$, whose invariant part is the ordinary part of $`V`$. As a graded space with action it is exactly the space used to compute the formal current counts at the trivial subgroup. This claim requires no rationality, holomorphicity or twisted-module assertion for $`W`$.

## Restoring the missing representation indices

Write


```math
X=\bigoplus_i R_i\otimes A_i,\qquad
 V_{\mathrm{ord}}=\bigoplus_i A_i\otimes B_i.
```


Here $`R_i`$ are the irreducible $`K`$ representations, $`A_i`$ the corresponding pairwise distinct $`A`$ modules, and $`B_i`$ the complementary graded multiplicity spaces. Include zeros. Regularity gives the decomposition by restriction, using the ambient admissible grading. Orthogonality and positivity follow from unitarity, by taking orthogonal complements at fixed complementary energy. The intrinsic form on each $`A_i`$ is the one from $`X`$, unique up to scale, so this fixes the metric on $`B_i`$.

Use [McRae, Theorem 4.7 and Corollary 4.8](https://arxiv.org/pdf/1810.00747#page=27) on $`X`$ and its compact finite group. Ordinary labels close under fusion. More concretely, expand the $`X`$ vertex map on $`i,j`$ into output $`k`$ as


```math
\sum_\alpha C_\alpha\otimes I_\alpha .
```


Take $`C_\alpha:R_i\otimes R_j\to R_k`$ coisometric orthogonal Clebsch maps, so summing their source projections over $`k,\alpha`$ gives the identity. Then the $`I_\alpha`$ form a basis of intrinsic intertwining operators. This is the actual vertex-map construction of the equivalence. We keep the spin phases of $`X`$ throughout.

For fixed complementary inputs and projected output, the ambient field decomposes in this basis. Indeed multiplying by the power $`z^{b_i+b_j-b_k}`$ for complementary grades $`b_i,b_j,b_k`$ restores intrinsic translation, by intrinsic energy commutation and total translation. Intrinsic Jacobi already holds on the projection. Restoring all grades writes the field as


```math
\sum_\alpha I_\alpha\otimes D_\alpha(z).
```


Each coefficient in the complementary series has the single power given by the three complementary grades. This argument also kills projections to nonordinary labels and makes the ordinary part a subalgebra.

Define $`Y_s=\bigoplus_{i\,\mathrm{of\ parity}\ s}R_i^*\otimes B_i`$ for $`s=0,1`$ and


```math
W=(X_0\otimes Y_0)\oplus(X_1\otimes Y_1).
```


On $`Y`$ use the auxiliary field with components $`\sum_\alpha (C_\alpha^*)_{\mathrm{dual}}\otimes D_\alpha(z)`$, where the map on representation duals is the **linear transpose of the Hilbert adjoint** $`C_\alpha^*:R_k\to R_i\otimes R_j`$. On $`W`$ multiply with the actual $`X`$ field in the other slot at the same coordinate. The total powers are integral since the conformal residues in $`X`$ are $`0,1/4`$, with opposite residues on the matched $`Y`$ spaces. The complementary energy is nonnegative, and its degree-zero space is just the vacuum by the full-algebra hypothesis. This gives lower truncation, finite grades and the unique vacuum.

The action is diagonal and descends to $`H`$. On its invariants insert the unnormalized canonical tensor of $`R_i\otimes R_i^*`$. Contracting on input gives $`C_\alpha C_\beta^*=\delta_{\alpha\beta}1`$, so this restriction is exactly the original ordinary product. In general equality on invariants would not suffice to prove locality. Here the independent intrinsic blocks detect every missing coefficient.

## Why locality lifts

Here are details of the detection argument. Work with four specified labels and complementary vectors, including a graded dual test at infinity. Use the cross ratio $`z`$ and positions $`\infty,1,z,0`$. For the product expansion in the disk, take one lattice four-point matrix element with its representation indices left open. It is multilinear in the external intrinsic vectors, valued in the finite-dimensional space of equivariant maps on the three input representations to the output representation. Denote it by $`F`$. The auxiliary four-point expansion is a formal series $`G`$ in the dual space, using the ordinary evaluation pairing of representation factors. Insert the canonical tensors at the three inputs. At the output of type $`l`$, extract the invariant copy by **normalized trace** on $`R_l`$. Thus the evaluation pairing below includes the factor $`1/\dim R_l`$. With raw trace the result would be $`\dim R_l`$ times the desired coefficient. With this convention


```math
F\cdot G=H_V
```


as series, with $`H_V`$ the actual rational four-point function on those invariant states. This is true in each bracketing and each order. The label of the output probe in this notation is the underlying output module, with its dual used for evaluation.

Vary all four intrinsic probes. For **every** $`z\ne0,1,\infty`$ the resulting $`F`$ span the equivariant space on a chosen branch. To see it first use the product expansion. The composites of Clebsch maps are a basis. Their coefficient functions are precisely the corresponding products of intrinsic intertwiners summed over the intermediate module. These blocks are linearly independent as germs with all external probes. One elementary verification uses the direct sum of the intermediate modules with one copy for each first intertwiner. Coefficients of the column of first intertwiners on all inputs span that sum. Indeed Jacobi makes their span an $`A`$-submodule, by commuting a mode across the intertwiner. A missing simple quotient would give a zero linear combination of the independent first intertwiners. Comparing the successive powers at zero with all external weights fixed now detects each second intertwiner separately. More explicitly one can restore the two independent coordinates by homogeneity, so this comparison is a comparison of two-variable product coefficients. At a regular point any constant functional killing all the evaluations kills their derivatives of every order, since intrinsic translation can be applied to the moving $`X`$ probe. Analytic continuation would kill all germs as well. This proves the assertion. The iterate and reversed product give the same spanning property, by continuation of the lattice blocks, with their common scalar for a change of branch or order.

For fixed parities all these lattice functions are rational times the same product of fractional powers of $`z`$ and $`1-z`$. This follows directly from the ordinary lattice formula, since the pairwise inner products modulo integers are determined by parity. In a disk choose enough probes to form a generically invertible matrix. Solving the displayed equations proves that $`G`$ converges as a germ with the reciprocal fractional factor. There is no assumption about convergence of complementary products here. One inverts a finite matrix over Laurent germs, and the formal solution is unique. Away from collisions a locally invertible choice exists at every point, so no pole from the determinant survives. The solutions agree on overlaps by the spanning property and rational continuation.

On continuation to a reversed or iterate disk, all $`F`$ acquire just the common lattice exchange or associator scalar relative to the respective expansion. This is the abelian intertwining algebra identity for $`X`$ on fixed parities. The scalar is independent of the intermediate label and the external probes. The $`H_V`$ satisfy ordinary rational duality. Therefore the corresponding $`G`$ transform by the inverse scalar, by the same full-rank argument. This also handles the many unmatched inputs in $`W`$. The lattice labels used to recover $`G`$ were matched to the complementary labels. Once recovered, the inverse scalar is valid for any lattice labels of the matching parities. Multiplying an arbitrary lattice component with an arbitrary complementary component gives a single rational function with poles only at collisions and with all three required expansions. Fixing representation indices instead of contracting them now gives precisely the matrix elements on arbitrary $`W`$ states. Uniform truncation follows from the nonnegative total grading in the iterate as well as the product. This is ordinary rational duality and gives Jacobi.

For clarity about the unit and stress, insert the vacuum label $`R_0=1`$ at an input. The Clebsch map is the identity, and there is a single intrinsic intertwiner with its usual vacuum normalization. The ambient vacuum field gives the auxiliary identity. The creation series factors with complementary translation $`K_{-1}`$ since the total translation is $`L_{-1}+K_{-1}`$. Inserting the complementary stress with intrinsic vacuum gives its usual modes on each $`B_i`$, by commutation with $`A`$. Their commutation with $`A`$ uses complementary translation zero on $`A`$. Inserting an arbitrary $`X_0`$ state tensored with the auxiliary vacuum gives just its lattice field. Thus the sum of the two stresses acts with the stated grading, translation and charge.

## The positive form

Equip $`Y`$ with the dual representation metric times the $`B_i`$ metric divided by $`\dim R_i`$. Use the tensor metric on $`W`$. This makes canonical insertion isometric. The same detection argument with **three** external probes tests the adjoint identity.

Here are the conjugation details. Use compact PCT on $`X_0`$, extended on $`X_1`$ by its antiunitary quaternionic intertwiner $`j_X`$ (on the lowest doublet use the invariant skew form). It commutes with the compact group, intertwines the compact real structure of $`X_0`$, and squares to the central sign. Only the action of $`X_0`$ is needed for this choice. On each isotypic piece it factors into antiunitary maps $`j_R\otimes j_A`$ to the conjugate piece. The ambient PCT preserves ordinary sectors and factors there as $`j_A\otimes j_B`$ by irreducibility. Use the dual of $`j_R`$ and $`j_B`$ together on $`Y`$. With the convention that the dual antiunitary sends $`f`$ to $`\overline{f\circ j_R^{-1}}`$, the induced conjugation on $`W`$ is isometric, agrees on invariants with the ambient one and squares to one. The possible scalar squares on the matched factors cancel. In particular the sign on $`X_s`$ is matched by the same sign on $`Y_s`$.

Compare the two sides of the unitary adjoint identity on arbitrary pure tensors and at positive real coordinate. The stress operators in it split. For the factor $`(-1)^{L(0)_{\mathrm{total}}}`$ use $`e^{\pi i L(0)}`$ in both factors, with total grade integral. On $`X`$ the adjoint expression is a fixed nonzero scalar times the original lattice three-point expression for each allowed parity triple. Indeed adjunction of a lattice intertwiner with the coordinate inversion, Hermitian pairing and the specified conjugation again gives an intertwiner of the same $`X_0`$ types, by the ordinary contragredient identity and covariance of the conjugation for $`X_0`$. Each such fusion line has dimension one. The same reasoning with conjugation alone applies to the PCT automorphism identity. These scalars need not be calculated. In either comparison the difference therefore has the common $`X`$ trilinear factor times a complementary trilinear tensor invariant under $`K`$. The identity holds on invariant inputs and tests by the original compact theory. Vary the intrinsic probes there. The intrinsic three-point tensors span the equivariant maps by the Clebsch basis argument, including at a fixed positive coordinate by translation. With one slot dualized by the metric, contraction with the complementary tensor is a perfect pairing on invariant tensors. Thus the difference vanishes on all indices. This proves positivity and invariance on $`W`$. Equivalently for these three-point tests one may fix homogeneous vectors throughout and use finite sums from the lowering exponentials.

See the [independent check](Review-Unfold.md), especially §§1–3. The additional argument there about all trace functions is unnecessary for [the charge-one result](One.md).

This construction uses the actual products, their compact forms and the semisimple intrinsic intertwiner basis. A character calculation by itself would supply none of the required Lie brackets.
