# Independent review of the two-Ising-vector argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private review, 9 December 2026. I read the 140-line version of `Two-Ising-vectors.md` with SHA-256 beginning `7cbe8a42adbc` and checked the cited results in the public literature. This is a classical review. I did not run Lean or use other project reports.

**Verdict.** I found no invalid implication in the marked recognition theorem, the pair count, the triangle or the simplicity proof. The first point I would expand is the identification of the full one-point matrix for the tensor product. The vacuum characters lose the ordering of the two factors. The tensor trace argument below resolves that issue. There is also a short way to obtain the shortest line directly from the inserted comparison, dispensing with the classification of Ising vectors in the fixed algebra.

## Independent derivation of the switched trace

Write $`U=I_e\otimes I_f`$, $`T=\omega_V-e-f`$. Normalize the invariant form by $`(1,1)=1`$. Since $`V_1=0`$, every weight-two vector is quasi-primary. Invariance makes $`e_1`$ self-adjoint. Skew symmetry and the same weight-one vanishing give $`e_1\omega_V=2e`$. Thus


```math
2(\omega_V,e)=(\omega_V,e_1e)=(e_1\omega_V,e)=2(e,e)=1/2.
```


Here $`(e,e)=1/4`$ follows from the central term and invariance. Consequently $`T_ne=0`$ for $`n\geq0`$. In particular $`n=0`$ works because $`e_0e`$ is the ambient translate of $`e`$ by creation inside the generated vertex algebra. The identical argument applies to $`f`$. The mode commutator formula now gives commutation with the generated algebra, and $`T_nU=0`$ for $`n\geq0`$. Both the ordinary grading and the bracket grading therefore restrict correctly. Indeed $`L[0]`$ is $`L(0)`$ plus a universal linear combination of positive modes. The bracket conformal-vector vacuum shift contributes nothing to that operator. This also verifies that ordinary zero modes agree termwise on mixed representatives.

For one Ising factor the three vacuum-insertion characters have different leading powers. Thus the familiar character matrix uniquely determines its one-point inversion matrix. For the tensor product use a pure insertion with ordinarily homogeneous factors $`u\otimes v`$. Its zero mode is a sum of mode products preserving *total* degree. Only the summand preserving the two separate degrees contributes to the trace. Hence the trace is the product of the two one-point traces. By linearity the same factorization holds for mixed ordinary weights. Bracket degrees add on pure bracket-homogeneous tensors, so the full matrix really is $`S_I\otimes S_I`$. This argument survives even when characters coincide.

For each factor use the three Lagrange polynomials on $`0,1/2,1/16`$ evaluated at its Zhu conformal class. Lift to states and take the nine tensor products. After dividing column $`i`$ by $`q^{h_i-1/24}`$ the test matrix tends to the identity at the cusp. Its determinant stays nonzero on an open set. This gives independence at the same value of $`\tau`$, which independence as functions over constant coefficients alone would not supply.

Regularity of $`U`$ permits the restriction even as a weak module. On each top multiplicity space the remaining energy is total energy minus $`h_i`$. Choosing graded copies is legitimate since the top spaces are stable under total energy and the two energy operators commute. The multiplicity series converge by the ambient dimension bound. Coefficientwise trace factorization thus gives holomorphic identities. For a bracket-homogeneous test, ambient inversion has scalar one by the nonzero ordinary character at $`i`$. Cancelling its weight factor against the intrinsic inversion factor gives


```math
F(u,\tau)\big(Sb(-1/\tau)-b(\tau)\big)=0.
```


Only **after** cancellation extend to the mixed test states. Invert on the open set and continue. Since $`S^2=1`$, inserting the two signs gives $`F(u,\tau)SDSb(\tau)`$ after inversion and removal of the weight factor. This proves the claimed identity and its inserted version. No commutant module theorem enters.

For precision cite [EMS, Theorems 2.1 and 2.3](https://arxiv.org/pdf/1507.08142#page=4) for the bracket formulation and [Dong–Li–Mason, Theorem 5.4 and equation (11.5)](https://arxiv.org/pdf/q-alg/9703016#page=50) for inversion on full trace functions. The latter acts on functions of the state, so a scalar for a one-dimensional trace space is independent of the insertion. [Zhu](https://doi.org/10.1090/S0894-0347-96-00182-8) supplies the top algebra. Quoting only the primary-vector wording of Zhu's Theorem 5.3.2 would obscure the descendant case. [Carnahan–Miyamoto, Theorem 5.24 and Corollary 5.26](https://arxiv.org/pdf/1603.05645#page=33) supply both fixed regularity and twisted rationality if required.

## Weights, reversal and the sign

A copy whose top has total weight $`d`$ starts after switching at $`d+h_{Pi}-h_i`$. Each factor adds $`1/2`$, subtracts $`1/2`$ or does nothing. The sole $`d=0`$ top gives weight one. All other tops have $`d\geq2`$. Equality at one there requires $`d=2`$ and two fermions. Descendants cannot add any further weight-one states. Thus the switched series has no pole, has a strictly positive constant, and cannot be the untwisted character. The involution is nontrivial. The nonzero modular scalar leaves the lowest exponent unchanged. The twist has bottom one and type zero. All three nonvacuum fixed-algebra modules have positive weight, including the original odd space. This checks the positivity premise before applying [EMS, Theorems 5.13, 5.16 and the end of §5](https://arxiv.org/pdf/1507.08142#page=20).

The integral twist contributes a current. The fixed space contributes none, so all currents are odd and commute under the Lie bracket. [Dong–Mason, Theorem 3(b)](https://arxiv.org/pdf/math/0203005#page=3) gives Leech and dimension 24 without a Moonshine hypothesis. An automorphism fixing its currents pointwise preserves every charge space, scales its one-dimensional ground line, and commutes with all oscillators. Products of ground exponentials make the scalars a lattice character. This proves the lift assertion by composition with standard inversion. Conjugation by a square root character removes the discrepancy.

There is a concrete check on the marking. Over the common fixed VOA the split order-two table has precisely two nonvacuum integral simple modules. One contains currents and the other has no currents. The latter is forced as the added module on returning to the original theory. The product of that module with itself has a one-dimensional space of intertwiners to the fixed VOA and is nonzero by simplicity. A square-root rescaling identifies any two such products, fixing the base and respecting the two signs. This proves the needed marked uniqueness and explains why the comparison of different pairs gives conjugacy. The same argument identifies the inversion extension with the FLM construction.

For the numerical check use EMS's type-zero normalization. The difference of the two source rows under the split order-two Fourier matrix is the sum of the two twisted rows, with coefficient one on each. More explicitly, restrict the actual twisted module to $`U`$, which it sees untwisted, and call its multiplicity column $`b^t`$. The inserted comparison gives $`F b^t=F P b`$ for every test after this normalization. The same determinant argument yields $`b^t=P b`$. All currents are therefore tops, one of type $`(\psi,\psi)`$ and 23 of type $`(0,0)`$. This justifies the claimed count in the source as well.

## A direct proof of the shortest line

The published classification route works. [Lam–Shimakura, Theorem 5.10, Proposition 5.13 and Lemma 5.14](https://arxiv.org/pdf/0810.5395#page=16) give exactly the needed statements after restricting the two Miyamoto signs to the common fixed algebra. Here is an alternative using the current calculation.

On the reconstructed current space put $`H=\ker((e+f)_1)`$ and $`D=H^\perp`$. The invariant form is nondegenerate there. The operator is self-adjoint and its two eigenspaces span, so $`H`$ is nondegenerate of dimension 23 and $`D`$ is a nondegenerate line. Each $`t\in H`$ is a vacuum-vacuum top. Thus $`e_n t=f_n t=0`$ for every $`n\geq0`$, including $`n=0`$ because translation kills the vacuum in each small factor. Skew symmetry gives $`t_n e=t_n f=0`$ in that range.

In the lattice Fock decomposition the zero modes for $`H`$ allow only charges in $`D`$. The strictly positive modes act by contractions and exclude every oscillator from $`H`$. Consequently both Ising vectors use only oscillators along $`D`$ and charges in $`D\cap\Lambda`$. At weight two the inversion-even oscillator space on a line has dimension one, spanned by the oscillator square. There are no roots. Two independent fixed Ising vectors therefore force a norm-four charge on $`D`$. It is unique up to sign. This also shows that the complex line comes from a real lattice line.

The resulting fixed weight-two space has dimension two. The explicit commuting line vectors of [Lam–Shimakura, Theorem 3.1](https://arxiv.org/pdf/0810.5395#page=6) are a basis. Under the product $`x_1y/2`$ they are the coordinate idempotents of $`\mathbb C^2`$. The only pair of nonzero orthogonal idempotents is this pair in either order. Conversely their two signs agree on the fixed algebra by Proposition 3.2. Their product is nonidentity by the switched trace and hence is the grading sign, by the marked multiplication argument. This gives all 98,280 pairs for one fixed sign. A change of lattice identification carries the recovered line with it.

## Triangle and simplicity

The octad and complementary two-coordinate vector work. Orthogonality gives commuting subalgebras. For an explicit source use [Lam–Shimakura, Theorems 3.1 and 3.3, Proposition 3.2, Lemma 4.6, Proposition 4.12 and Theorem 4.13](https://arxiv.org/pdf/0810.5395#page=12). The last quotient records the isometry only modulo simultaneous inversion. Thus it is best to say that an octad sign change **represents the image**. There is no chosen action of the original Moonshine automorphism on the reconstructed 24 currents. The nontrivial image suffices. Naturality gives commuting signs. The three products are nonidentity, conjugate by marked recognition, and multiply to one.

For a direct source on the actual VOA centralizer add [Carnahan, Theorem 4.4(5) and Lemma 4.5](https://arxiv.org/pdf/2206.15391#page=17). These precede that paper's simplicity theorem and give the extraspecial subgroup and normal structure. Lam–Shimakura Theorem 4.13 and Lemma 5.17 identify the restriction sequence. The shape of an extension alone would leave the commutator pairing unspecified. The plus type is unnecessary. Carnahan's Lemmas 4.8–4.11 are also a close precedent for the group argument. No identification with the already simple historical group is needed.

The finite-point argument is valid over $`\mathbb C`$. The weight-two product is commutative, and total absence of the eigenvalue one makes each Ising point a zero-dimensional component of the idempotent locus. This gives the finite conjugacy class and, using the finite centralizer, a finite group. For a normal subgroup missing the centralizer, all three elements act without nonidentity fixed points by conjugacy. Each acts by inversion by the finite injectivity argument. Their product forces inversion to be trivial, hence the subgroup is trivial. In the other case the subgroup contains the central sign, then an element outside the extraspecial subgroup by the triangle, then the whole centralizer. The Sylow center is exactly the central sign subgroup since the Sylow group contains the extraspecial subgroup and its centralizer inside the local group is that center. The normalizer condition and Frattini argument now apply as written. The quotient by the extraspecial subgroup already guarantees nonabelianness.

## Scope and wording

I would change “Equivalently” before the least-charge observation to “As a consequence.” The minimum and the underlying isomorphism class say less than marked recognition. The last equivalence with unrestricted uniqueness in the stated class is valid. The proof does not provide the two factors in every such VOA. The historical group identification can remain separate, as in [Höhn–Seysen, Theorems 2.16 and 5.7](https://arxiv.org/pdf/2508.01037). I have assessed the deductions using the cited theorems, without independently reproving their underlying classification and modularity results or assessing priority.
