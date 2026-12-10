# Energy in every direction

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

A [subsequent argument](HairMoving.md) needs just one moving charge-one stress tensor and dispenses with the entire assignment of axes. The proof below gives a separate route.

Here is a different question that might lead directly to the Monster.

In elementary mechanics a particle has a kinetic energy in each direction. Pick three perpendicular axes, add the three contributions and you get its total kinetic energy. Choose a different set of perpendicular axes and the individual terms change, but the sum is the same.

Can a quantum theory have this property even when its full laws have only finitely many symmetries? In how many directions can we do this?

The distinction is familiar in a crystal. One can resolve the kinetic energy along any axes. Most rotations do not preserve the arrangement of atoms. Here the tensor that describes energy can be resolved in continuously many ways. A symmetry must also preserve **all the other products**.

## Proposed answer

Take a smallest nontrivial complete unitary chiral theory with no currents. Currents are weight-one states. Under [Han’s preprint theorem](https://arxiv.org/pdf/2611.28814v1#page=1), their absence is equivalent here to finiteness of the full automorphism group. The proof below can simply assume absence of currents, independently of that preprint. The size is central charge. Use strongly rational holomorphic bosonic VOAs, with a positive Hermitian form normalized on the vacuum. Real means fixed by its PCT conjugation. The minimum is 24 by [Dong and Mason](https://arxiv.org/pdf/math/0203005#page=3) and existence of Moonshine.

For each line $`p`$ through the origin in real $`d`$-space assign a real local stress tensor $`e(p)`$. We require that for **every** orthonormal basis the assigned tensors sum to the total stress $`\omega`$. Each assigned tensor must itself obey the stress tensor multiplication rule. In VOA language it is a real Virasoro vector in weight two. The contribution along one line must be the same whichever perpendicular directions complete the basis. We impose no continuity, rotation action, prescribed charge per term, lattice, orbifold, choice of currents in a second theory, or optimization of how many states survive a projection.

**The proposed maximum is 24 directions in a basis. Moonshine appears to be the only theory attaining it.** Its symmetry group is therefore the Monster. The argument uses classical theorems. It needs human checking, especially the passage from weight two to the full fields and the following [extension argument](HairEnergyExtension.md). This is a private research proposal. There is no novelty claim.

## Why the answer is so restrictive

Three steps connect the question about directions to the group.

1. **Every frame gives the same total.** A theorem of Gleason says that this consistency alone forces the direction dependence to be quadratic. Specifying the energies along a fixed set of axes and their pairwise bisectors then determines them along every line.
2. **One unit of central charge per direction is the minimum.** Mixing two axes produces a state with one unit of energy along each. The unitary Virasoro classification rules out such a state for a component with central charge below one. With 24 units to distribute we can therefore have at most 24 directions.
3. **At equality the quadratics determine actual fields.** Their products give exactly the even observables of 24 free oscillators. The individual oscillators would be currents, which are absent. Completing the even observables consistently requires additional states. A trace identity counts these and leads to the same sign symmetry as in the classical Moonshine construction.

The argument here spends most of its effort on step 3. In particular, a coincidence between two small multiplication tables would not by itself identify the whole theory.

The requirement concerns *local stress tensors*. Dividing a number called energy into equal fractions in every basis does not work. A nontrivial scalar fraction of the full stress fails the stress multiplication rule. The directions are internal labels. They need not be physical spatial coordinates.

One can even phrase the local condition using only the degree-two product $`e*e=e`$. With no currents, skew symmetry then gives $`e_0e=L_{-1}e`$, and the other singular products are $`e_1e=2e`$, $`e_2e=0`$, and $`e_3e=(e,e)\mathbf1`$. These are the Virasoro relations with charge $`2(e,e)`$. Allowing zero values would not change the result, since the frame argument makes every axis have the same positive charge.

**Why the assumptions matter.** A single basis gives no rule for combining contributions after a change of axes. Ordinary lattice theories allow the rule in every basis but retain currents. And insisting that rotations preserve every product of the full theory would impose a completely different symmetry requirement. Our condition involves only the decomposition of the local stress tensor.

[Independent check of the passage to free fields](HairFrameReview.md) · [Review of the proposed characterization](HairFrameAudit.md). The first review uses the full first mode as the Griess product. Here we divide it by two so the identity is the stress tensor. The underlying formulas agree.

## 1. Addition in every frame determines the multiplication

It suffices to consider $`d\ge3`$. Write $`a*b=a_1 b/2`$ on the real weight-two space. The identity is $`\omega`$ and a stress vector is idempotent. The product is commutative and the positive inner product is invariant for it, since weight one is zero. Each assigned vector is bounded since


```math
(e,e)=(e,\omega).
```


By [Gleason's theorem on real frame functions](https://mathweb.ucsd.edu/~nwallach/gleasonq.pdf), applied to each coordinate after adding a constant to make it nonnegative, $`e(p)`$ is quadratic in a unit vector along $`p`$. Equivalently there is a linear map $`\Phi`$ on real symmetric matrices taking every line projection to its assigned vector and $`I`$ to $`\omega`$.

Two orthogonal lines give elements with zero product. To see this, $`L^e_0=e_1`$ is positive semidefinite. It is self-adjoint on finite grades. If it had a negative eigenvalue, take a corresponding eigenvector at the least ambient grade allowing any negative eigenvalue. Applying $`L^e_1`$ must give zero by minimality. The squared norm after $`L^e_{-1}`$ is then twice that negative eigenvalue times the starting norm squared, impossible. Hence for two stress vectors $`(e,f)=(e*f,f)\ge0`$. In a frame the sum over $`f`$ already equals $`(e,e)`$. Every other term vanishes, forcing $`e*f=0`$. Their Virasoro actions commute. Indeed $`e_2 f=0`$ by weight, $`e_3 f=0`$ by the form and $`e_0 f=L^e_{-1} f=0`$ by the same norm identity. Here $`L^e_n`$ raises ambient weight by $`-n`$, with adjoint $`L^e_{-n}`$ since $`e`$ is real and quasi-primary.

Diagonalizing any symmetric matrix now shows


```math
\Phi(A^2)=\Phi(A)*\Phi(A).
```


Polarization gives the Jordan product $`(AB+BA)/2`$. This simple Jordan algebra embeds since $`\Phi`$ is unital. Its invariant form is a scalar multiple of the trace form. For instance invariance makes the commutators of multiplication operators skew, and these generate the infinitesimal orthogonal changes of coordinates. The functional pairing with $`I`$ is therefore a multiple of trace, which fixes the full pairing by invariance. Each axis thus has charge $`c/d`$.

## 2. A bound from one mixed term

Let $`e_i`$ denote the image of a coordinate projection and let $`X_{ij}`$ be the image of the symmetric matrix with ones at $`(i,j),(j,i)`$ for $`i\ne j`$. Its separate energies $`L^{e_k}_0`$ are one at $`i,j`$ and zero elsewhere. It is highest weight in every factor. Modes raising the Virasoro index to one hit the absent weight one, index two gives zero by the trace form, and higher ones vanish by grading.

A unitary Virasoro representation with a highest vector of weight one requires central charge at least one. In the [unitary discrete series](https://arxiv.org/abs/1012.6003) below one the weight formula would require


```math
|(m+1)r-ms|=2m+1,
          \quad 1\le r<m,\quad 1\le s\le m.
```


Changing to the complementary labels if needed gives the positive sign. Reduction modulo $`m`$ forces $`r=1`$, hence $`s=-1`$. This proves $`d\le c`$.

At equality each axis has charge one. In Moonshine the even free oscillator algebra supplies the assignment $`e(p)=h(-1)^2\mathbf1/2`$ for a unit direction $`h`$. These squares are real in the compact convention even when $`h`$ itself changes sign under conjugation. So 24 is attained.

## 3. Why these quadratics generate the even free fields

Now set $`d=c=24`$. Let $`W`$ be generated by this copy of the real symmetric matrices over the complex numbers. It is simple since it is closed under conjugation and the invariant form restricts nondegenerately. The commuting Virasoro algebras give the full conformal subalgebra $`T=L(1,0)^{\otimes d}`$. We claim $`W`$ embeds over $`T`$ into the tensor power


```math
L=(V_{A_1})^{\otimes d}
```


of the rank-one root lattice theory. The next section proves this claim. The benefit is that weight one of each lattice factor is now a three-dimensional space with a nondegenerate symmetric form $`a_1b`$ and Lie bracket a nonzero multiple of cross product in orthonormal coordinates.

In $`L`$ each $`X_{ij}`$ belongs to the tensor product of these three-dimensional spaces at $`i,j`$, all other factors being vacuum. Regard it as a three-by-three matrix $`A_{ij}`$, with the transpose for reversed order. Since


```math
(X_{ij})_1 X_{ij}=2(e_i+e_j),
```


its component of separate weights $`(1,1)`$ vanishes. But that component brackets the two currents in each factor, hence is a nonzero multiple of the cofactor matrix of $`A_{ij}`$. Every minor of size two vanishes. The matrix has rank one and squared norm one by the trace form.

For distinct $`i,j,k`$ we have $`(X_{ij})_1 X_{jk}=X_{ik}`$. The common factor contracts the two currents by their form. Thus


```math
A_{ij} A_{jk}= A_{ik}.
```


All the lines at a fixed endpoint coincide by equality of images. The lines are nonisotropic by the nonzero norm. Choose a unit vector $`h_i`$ on each. The remaining scalars are signs with $`\epsilon_{ij}\epsilon_{jk}=\epsilon_{ik}`$, absorbed by changing the signs of the $`h_i`$. We have $`X_{ij}=h_i(-1)h_j(-1)\mathbf1`$. Each $`e_i`$ is the stress of this single oscillator. For example the rank-one lattice stress has that expression for a Cartan unit, and the complex adjoint rotation group carries a Cartan unit to any norm-one vector.

Thus the image is generated by the ordinary free quadratics. These generate the simultaneous sign invariants $`M(1)^+`$. For clarity, separate translations by $`L^{e_i}_{-1}`$ and $`L^{e_j}_{-1}`$ give all mixed pairs of derivatives. To produce a pair on one axis take the product


```math
:h_i\partial^b h_j:(z)\ :\partial^n h_i\,h_j:(0).
```


For $`b>m+n`$ its pole of order $`b+2-m`$ comes only from contracting the $`j`$ fields and expanding the remaining $`i`$ field to order $`m`$. It gives a nonzero multiple of $`:\partial^m h_i\,\partial^n h_i:`$. Normal products then give every even monomial by induction on oscillator length, as other contractions have smaller length. See also [the directional calculation in a different setting](HairDirectionReview.md).

This identification respects the compact conjugations on the **generated algebras**, even if the embedding into $`L`$ used a complex change of coordinates. Identify the new unit directions with standard free directions. The two conjugations then fix the same real quadratic generators. The invariant forms agree by normalization.

## 4. The embedding, with the choice of normalization made explicit

Here is a direct argument for the tensor power. It is related to the rank-one extension results in [Carpi, Gaudio and Giorgetti](https://arxiv.org/pdf/2609.00347), particularly their discussion of discrete series. One must check the passage to several commuting copies.

By unitarity decompose $`W`$ orthogonally into irreducible highest-weight modules for $`T`$. Take simultaneous eigenvectors in the least remaining total grade. Positive modes kill them. The generated highest-weight modules are simple by adjunction and the one-dimensional highest line, and orthogonal complements are stable. Repeat grade by grade.

Only the discrete labels


```math
H_a=\bigotimes_i L(1,a_i^2),\qquad a_i\ge0
              \text{ integers}
```


occur. Here are details of the restriction. In a single factor a highest-weight input of weight one, multiplied against a highest-weight input of weight $`j^2`$, can reach only weights $`(j-1)^2,j^2,(j+1)^2`$. Indeed the null vector


```math
(L_{-1}^3-4L_{-2}L_{-1}+2L_{-3})v=0
```


is checked by the Virasoro relations at charge and weight one. On a three-point highest matrix coefficient $`z^a`$ it gives $`(a+1)(a^2-4j^2)=0`$, with $`a`$ the output weight minus $`1+j^2`$. The Ward contributions from $`L_{-2}L_{-1}`$ and $`L_{-3}`$ are $`a(j^2-a+1)`$ and $`a-2j^2`$ after removing the common power. Highest matrix coefficients determine the intertwiner by Virasoro recursion. With the vacuum as one input only the unchanged label is possible. Apply this in the separate factors, since $`W`$ is spanned by iterated generator modes. More generally [Milas, Proposition 3.2 and equation (9)](https://arxiv.org/pdf/math/0003225#page=9) bound arbitrary irreducible outputs. With input weights $`r^2,s^2`$ take the labels $`2r,2s`$ there, ordering them by skew symmetry. The allowed spins are $`|r-s|,\ldots,r+s`$, each with intertwining dimension at most one. See also [the rank-one fusion references, eq. (17)](https://arxiv.org/pdf/2609.00347#page=33). The passage to separate factors throughout uses [Abe, Dong and Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7) iterated on ordinary modules. Their finiteness condition holds by the rank-one bound. The lattice realization below supplies every allowed channel.

Write


```math
W=\bigoplus M_a\otimes H_a,\qquad
               L=\bigoplus R_a\otimes H_a .
```


In the rank-one lattice decomposition the multiplicities are the integer-spin irreducibles of $`SO(3)`$. See [McRae, Example 4.12](https://arxiv.org/pdf/1810.00747#page=28), taking the integral root lattice part. Thus $`R_a`$ is the corresponding outer tensor product for $`G=SO(3)^d`$. For each allowed channel fix an equivariant projection $`p_{ab}^c:R_a\otimes R_b\to R_c`$ and the dual splitting $`s_c^{ab}:R_c\to R_a\otimes R_b`$, normalized by $`p s=1`$.

Each allowed channel of multiplication in $`L`$ is nonzero. By [McRae, Lemma 3.4](https://arxiv.org/pdf/1810.00747#page=16), the map sending $`u\otimes v`$ to $`Y(u,z)v`$ is injective on the algebraic tensor product in this simple lattice theory. Fix a nonzero vector in each of the two input Virasoro modules. The resulting map on $`R_a\otimes R_b`$ is equivariant and injective. Each allowed $`R_c`$ occurs there, so its image in the corresponding isotype cannot vanish.

We may therefore normalize each Virasoro intertwiner using $`L`$, making the multiplicity tensor exactly $`p_{ab}^c`$. Denote the corresponding multiplicity map in $`W`$ by $`m_{ab}^c`$. Form


```math
A=\bigoplus_a M_a\otimes R_a^*
```


with multiplication in channel $`c`$ given by $`m_{ab}^c\otimes(s_c^{ab})^*`$. Use the canonical projections in the vacuum channels involving the tensor unit. The vacuum supplies a unit. Skew symmetry gives commutativity. Indeed the scalar for reversing the normalized intertwiner is the same in $`W`$ and $`L`$, and dualizing the corresponding splitting contributes its reciprocal.

For associativity fix three input labels and one output. The two bracketings give bases $`P_e,Q_f`$ of equivariant projections, composed along the two trees with intermediate labels $`e,f`$. Write $`P_e=\sum_f S_{ef}Q_f`$. The composed splittings $`P^e,Q^f`$ are the exact dual bases by composition to the output. With external Virasoro states and dual output fixed, write $`B_e,D_f`$ for the corresponding two sets of iterated Virasoro matrix elements.

Associativity in $`L`$ gives $`D_f=\sum_e S_{ef} B_e`$ as rational functions in the two insertion coordinates with the usual expansions understood. Indeed projecting the multiplicity slots against the dual bases isolates each iterated function from the actual rational lattice matrix elements. There is no need to assume separate analytic continuation for abstract infinite sums.

The $`B_e`$ are independent **as all external states vary**. Coefficients of the direct sum of the inner intertwiners span the direct sum of the intermediate simple modules. This span is a $`T`$-submodule by the mode commutator formula, and every projection is nonzero. The summands are inequivalent and the sum finite. Thus one can test each nonzero outer intertwiner separately. Independence includes the case of coincident total intermediate weights.

Associativity in $`W`$ now forces its two composed multiplicity maps to satisfy $`m_e=\sum_f S_{ef}n_f`$. Equivalently


```math
\sum_e m_e\otimes P^e=\sum_f n_f\otimes Q^f .
```


Pairing this identity with the dual slots is precisely associativity in $`A`$. Using the projections in place of the dual splittings here could give an incorrect normalization.

This nonzero commutative algebra has a complex character. Indeed take a maximal ideal. Its residue field has countable linear dimension over the complex numbers, which excludes a transcendental element $`t`$ since the reciprocals $`(t-z)^{-1}`$ for complex $`z`$ would be uncountably independent. Write the character on the summands as maps $`f_a:M_a\to R_a`$. Multiplicativity says


```math
f_a(u)\otimes f_b(v)
           =\sum_c s_c^{ab} f_c(m_{ab}^c(u,v)).
```


Applying each projection says exactly that the $`f_a`$ together preserve all fields in our normalization. They preserve the vacuum and the copy of $`T`$. The resulting map $`W\to L`$ is injective by simplicity. This proves the embedding.

## 5. Where the finite group enters

The argument to this point recovers the even free fields from just a rule for resolving the stress in every frame. The remaining extension calculation is [given separately](HairEnergyExtension.md). Only §§1–3 of that argument are needed here. There is a particularly short count at energy two. Write $`m`$ for the multiplicity of the module with half-integer oscillator frequencies and integral total weight. Its lowest level has 24 states. A weight-four primary has zero torus trace by modularity. Averaging a suitable such primary over directions and taking its trace on level two gives


```math
0=-138-\frac{196884-300-24m}{156}+\frac{3m}{16}.
```


The three terms come respectively from the 300 quadratics, the ordinary nonzero momenta and the half-integer modes. Thus $`m=4096`$. Fusion gives a sign symmetry negating precisely the last family. Its trace at level two is 276 and its full trace series agrees with that of the defining Moonshine sign. The reverse orbifold restores the ordinary currents and gives the Leech lattice. Reversing once more identifies Moonshine. The full group is the Monster by [the classical identification](https://arxiv.org/pdf/2508.01037#page=25).

The complex VOA identification suffices for the full automorphism group. [Dong and Lin, Theorem 4.15](https://arxiv.org/pdf/1308.2361#page=27) supply the standard unitary structure. For the unitary identification see [Carpi, Kawahigashi, Longo and Weiner, Proposition 5.19 and Theorem 5.21](https://arxiv.org/pdf/1503.01260#page=40). The normalized unitary structures are isomorphic. Since the full group is finite, it also preserves the unitary structure.

A rotation of directions always makes sense in the even free fields. Only some transformations preserve the completed multiplication. Other symmetries can take that entire choice of directional fields to another, as in [the explicit triality calculation](LeechReason.md). That distinction explains how a finite group is compatible with the continuous family of directions.

This proposes a characterization from internal energy measurements. The condition of admitting such measurements in every frame still needs physical motivation if the aim is to deduce the Monster from pure gravity. Ordinary rotational invariance of space does not supply it.
