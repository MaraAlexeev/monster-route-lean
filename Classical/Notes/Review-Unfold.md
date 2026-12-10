# Review of Unfold and a holomorphicity argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Pass with an output normalization clarification.** I find the construction gives the claimed unitary charge-24 algebra, with its stated graded space, diagonal action and ordinary invariant part. This uses the compact identification and intrinsic regularity stipulated in [Unfold](Unfold.md). I found a stronger consequence below. The two independent group actions give modularity of **all** one-point traces on the new algebra. This leads to strong rationality and holomorphicity without assuming either property of the original coset. This extra argument is proposed for independent review.

## 1. The field and the representation test

[McRae, Theorem 4.7, Corollary 4.8 and Remarks 4.9–4.10](https://arxiv.org/pdf/1810.00747#page=27) give tensor closure inside the full intrinsic module category, since regularity provides that vertex tensor category. The construction uses the actual vertex map on the weight-lattice abelian intertwining algebra. The compact action includes its grading characters. Thus after choosing Clebsch coisometries the extracted operators really are a basis. Abstract equality of fusion multiplicities alone would leave a basis problem.

Multiplication by $`z^{b_i+b_j-b_k}`$ has the right sign. It removes the complementary shift from the output-minus-input exponents. Intrinsic $`L_0`$ commutation gives the intrinsic derivative property after this adjustment. All intrinsic Jacobi terms use the same complementary grades. Thus the proposed decomposition of projected ambient fields holds, including zero on nonordinary outputs. Coisometries are orthonormal for the normalized trace at their target. Changing such a basis changes the two complementary factors contragrediently. In particular the linear transpose of the Hilbert adjoint is the right Clebsch map on dual indices.

Canonical insertion with the **unnormalized** identity tensor works. On output one should evaluate on this invariant copy by normalized trace. With raw evaluation on every representation wire, the four-point contraction is $`\dim R_l`$ times the original matrix element for output label $`l`$. Indeed the composite coisometries satisfy $`C_\alpha C_\beta^*=\delta_{\alpha\beta}I_{R_l}`$. Either divide the output probe by $`\dim R_l`$ or put that constant on the other side. The Hermitian prescription in the draft already includes the correction via the output metric.

The invariant diagonal subspace is exactly the canonical image by Schur's lemma. There is a **larger** product-preserving action of $`K\times K`$. One copy acts on $`X`$ alone and the other on $`Y`$ alone, since both fields separately intertwine their respective actions. On the diagonal the two central signs cancel. The resulting $`H`$ action is faithful on the included $`X_0`$.

## 2. Analytic lifting

For the spanning step, stack the first intertwiners as a column into the labeled sum of intermediate modules. The linear span of all its coefficients is stable under each intrinsic mode by the intertwiner commutator formula. A missing simple quotient would project the column to a nontrivial linear combination of basis intertwiners identically zero. Thus that span is the entire algebraic sum. A relation among the four-point blocks as germs on all external inputs can now be tested on every column coefficient. One may first restore the outer coordinate by total homogeneity on homogeneous inputs. Each second intertwiner is then tested on arbitrary vectors in its own intermediate copy. Their independence proves full rank. At a regular point a constant functional vanishing on every evaluation also annihilates all derivatives there by translating the moving intrinsic input. This proves pointwise full rank by continuation, even when a particular minor vanishes.

In the matching-label tests let $`p(z)`$ be the common product of fractional powers. The entries of $`F/p`$ are rational, directly by expanding the lattice fields, whose momentum pairings modulo integers depend only on parities. All complementary product expansions make sense as one-variable Laurent series with the reciprocal fractional powers. Indeed the intermediate complementary energies have a lower bound, fixed residue and finite multiplicities. The combined coefficient uses finitely many terms. For fixed external complementary probes, $`G`$ is the **same vector** for every choice of intrinsic probes. Divide out $`p`$ on the lattice side. Invert any generically square nonsingular row system over the rational function field. Its solution for $`pG`$ agrees with the formal one by inversion in Laurent germs. Every further test row therefore holds rationally. At any noncollision point a nonsingular local system removes any potential pole there.

One must also account for the many unmatched inputs of $`W`$. For fixed external parities the abelian intertwining identity changes every lattice component by the same exchange or reassociation scalar, after the corresponding reordering of external indices. The matching tests force the inverse scalar on the complementary vector by full rank and rational duality in $`V`$. This argument does not claim scalar continuation of each separate intrinsic intermediate block. The comparison is for the whole equivariant map with its open indices. The scalar depends only on parities, so arbitrary **unmatched** lattice indices in $`W`$ cancel it just as well. The product rational function has poles only at collisions and has the three specified expansions.

Homogeneity restores two variables. For the diagonal pole the iterate bound depends only on the two colliding inputs, since total grading is nonnegative. Likewise the reversed product bounds the zero-coordinate pole needed for weak associativity. Ordinary rational duality thus gives Jacobi. For a separate derivative check, differentiate the invariant field decomposition and subtract the intrinsic derivative on the first input. Independence at a fixed coordinate with all intrinsic probes gives the complementary derivative with the complementary translation on that input. This identity then also holds for unmatched inputs.

The vacuum-label tests give creation and both stress actions as in the draft. Only the auxiliary vacuum has complementary degree zero. In particular grades are finite, nonnegative and integral with a single vacuum, and the two commuting stresses give the stated charge.

## 3. Conjugation and adjunction

A conjugate of the unitary $`X_1`$ module is again the unique spin module. Choose the anti-intertwiner isometrically. On the compact lowest doublet it is quaternionic up to phase, hence its square is minus identity everywhere by irreducibility. It commutes with the compact group by covariance of the compact current zero modes. Restricting $`j_X`$ to an isotypic piece gives $`j_R\otimes j_A`$ to the conjugate piece, with isometric factors. The ordinary sector is PCT stable by this same list of conjugate intrinsic modules. Its conjugation factors as $`j_A\otimes j_B`$ by the intrinsic commutant and is isometric for the chosen multiplicity metrics. If the composite on $`R`$ going to the partner and back has phase $`\rho`$, the composites on $`A,B`$ have phases $`(-1)^s/\rho,\rho/(-1)^s`$. Dualizing the representation conjugation gives $`\bar\rho`$. Hence the square on $`Y_s`$ is $`(-1)^s`$ and that on $`W`$ is one. The identity tensor is transported to the identity tensor. Take the usual vacuum phases.

To spell out the adjoint comparison, use Hermitian forms linear in the second argument. Let $`U,M,N`$ denote the three $`X_0`$ types in an allowed parity pattern. Let $`I'`$ be the lattice intertwiner taking $`U,N`$ to $`M`$, and write $`\iota_M(b)=(b,-)_M`$ for the antilinear map to the restricted contragredient. Put $`T_z=e^{zL_1}e^{\pi iL_0}z^{-2L_0}`$ for $`z>0`$. The lattice factor of the proposed adjoint side is


```math
(I'(T_z j_X a,z^{-1})c,b)_M
 =\overline{\bigA_0(I')(j_X a,z)\iota_M(b)\big (additional notebook, c)} ,
```


where $`A_0`$ is the usual contragredient intertwiner with this branch. By unitarity of the ordinary modules, $`\iota_M`$ and $`\iota_N`$ transport compact conjugation to the contragredients. Equivalently, apply $`\iota_N^{-1}`$ to the vector in brackets. Conjugating the intrinsic Jacobi identity now gives a nonzero intertwiner on $`U,M`$ to $`N`$. The fusion line has dimension one, so the factor is a constant times the forward lattice factor $`(c,I(a,z)b)_N`$. This argument never assumes $`j_X`$ is already a PCT automorphism on the whole abelian intertwining algebra. For the automorphism comparison itself, simple conjugation of the intertwiner gives the analogous scalar.

The complementary tensor in either difference is $`K`$ invariant. The two Hermitian sides may use different output dimensions. Keep their separate $`1/\dim R`$ factors inside this tensor. On canonical inputs the comparison holds because canonical insertion is isometric and preserves fields, stress and conjugation. Varying intrinsic probes annihilates the complementary difference against all invariant tensors of the dual index type, by the three-point version of the spanning argument. That pairing is perfect by finite group averaging. Hence the difference vanishes before contraction. The phases split consistently because total weights are integral. The check at positive real coordinates suffices coefficientwise by grading. These steps give a positive unitary form. In particular $`W`$ is simple, since a proper graded ideal misses the vacuum and its orthogonal complement is invariant by the adjoint identity.

## 4. Additional result proposed for review. Every one-point function is modular

Write $`C=B_0=\operatorname{Com}(A,V)`$. Include all simple $`A`$ labels in this paragraph, putting zero for absent multiplicities. For $`b\in C`$ of complementary bracket weight $`k`$ let $`T_i(b)`$ be the formal complementary trace of $`o(b)`$ on $`B_i`$, shifted by $`23/24`$. For any $`a\in A`$ of bracket weight $`l`$ one has


```math
Z_V(a\otimes b)=\sum_i Z_{A_i}(a)T_i(b).
```


Here $`a\otimes b`$ means the commuting tensor-subalgebra insertion. On taking the diagonal trace, the two separate degree shifts must both be zero. This applies termwise to bracket-homogeneous sums of ordinary homogeneous states. The bracket grading on this tensor subalgebra is additive.

One should justify convergence of the traces with $`b`$ inserted. No coset modular theorem is needed. The rows $`Z_{A_i}(a)`$ span generically by the Zhu top-algebra test as in [ForceMotion](ForceMotion.md). For independence one can even work at **every** interior point. A constant relation against all insertions there persists for every derivative, by Zhu's $`L[-2]`$ recursion, which expresses the derivative of each row in terms of rows for other insertions with holomorphic scalar coefficients. This would contradict generic independence. Thus invert a finite test matrix first in Laurent germs at the cusp (allow a common fractional parameter), solving for the formal column by convergent functions. All additional rows hold by continuation. Switching minors now removes all interior poles. The prescribed translation phases and lower bounds then give convergent Fourier series throughout the upper half-plane.

Apply the one-point transformation to $`V`$ and $`A`$, then cancel the test rows. For inversion,


```math
S_A T(b;-1/\tau)=\tau^k T(b;\tau).
```


Translation gives the inverse translation matrix. Let $`R`$ be restriction from the two $`X_0`$-module labels to $`A`$. As in [the boundary note](Icosahedral-boundary.md), $`R`$ intertwines both modular matrices by transforming arbitrary $`a`$ tests. On $`W`$ the same insertion $`a\otimes b`$ acts in the two separate factors. The second factor really carries the given $`o(b)`$ on each $`B_i`$, since the incoming intrinsic and representation labels are vacuum. Hence


```math
Z_W(a\otimes b)= Z_X(a)\,R T(b),
```


where $`Z_X`$ is the row of the two lattice module traces. This transforms with scalar weight $`k+l`$ and ordinary integral translation.

Finally average **any** bracket-homogeneous $`W`$ insertion over the two independent binary groups. The trace is unchanged, grade by grade, and the average lies in


```math
W^{K\times K}=A\otimes C.
```


The first factor invariance keeps only $`A`$ inside $`X_0`$ and the second keeps only $`B_0`$. This proves the scalar modular law for every one-point trace, including convergence. Averaging over just the diagonal group would leave too much.

## 5. From modularity to a holomorphic theory

Let $`d=\dim W_1=72+12t`$ in the [boundary notation](Icosahedral-boundary.md). In particular $`d>24`$. For currents $`u,v`$ write $`u_1v=\beta(u,v)\mathbf1`$. They are primary by unitarity and $`W_0=\mathbb C\mathbf1`$. Use the elementary genus-one recursion as a formal trace identity on $`W`$. The constant term for $`u[-1]v`$ is


```math
\operatorname{Tr}_{W_1}u_0v_0-(d-24)\beta(u,v)/12 .
```


This follows from the same $`E_2`$ correction used in the boundary note. Equivalently expand $`u[-1]v=u_{-1}v+\tfrac12u_0v-\tfrac1{12}u_1v`$ and take the grade-one trace directly. The first term contributes the Killing trace and two vacuum contractions, and the bracket term $`u_0v`$ has zero adjoint trace. By §4 this is a weakly holomorphic scalar weight-two form, so its constant term vanishes. Consequently


```math
\kappa=(d-24)\beta/12.
```


The Killing form is nondegenerate, and $`W_1`$ is semisimple.

The unitary current vacuum representations are integrable at positive integral levels. One can see integrality directly by the norm recursion on successive highest-root creations, with factors $`m(k-m+1)`$ at step $`m`$ in long-root level $`k`$. The zero-norm vector vanishes, giving the integrable simple affine vacuum representation. Different simple ideals commute. Each has $`h^\vee/k=(d-24)/24`$. The sum of the Sugawara charges is therefore exactly 24. The real complementary stress has norm zero and vanishes. Thus $`W`$ is a **conformal extension** of the tensor product of these strongly rational affine theories.

Apply [Creutzig–McRae–Shimizu–Yadav, Theorem 1.1 and Theorem 4.10](https://arxiv.org/pdf/2409.14618#page=4). A simple nonnegatively graded VOA extension of a strongly rational VOA is strongly rational. Now compare the full one-point modular law of §4 with Zhu modularity for $`W`$. Independence at all insertions forces its vacuum $`S`$ row to have no nonvacuum entry. Since all vacuum-row entries of this modular category are nonzero, there can be no other simple. This proves holomorphicity.

The new argument uses the actual unitary extension. It does not by itself identify its Lie type, prove regularity of an arbitrary nonabelian fixed theory, or produce a cyclic path back to the original $`V`$.
