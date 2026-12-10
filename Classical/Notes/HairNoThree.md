# Why the full symmetry group is finite and simple

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Scott Carnahan asks in §6, question 1](https://arxiv.org/pdf/2206.15391#page=22) whether one can prove finiteness and simplicity of the Moonshine automorphism group by a vertex-algebraic method without triality. Here is a proposed answer in a precise sense. **The only extra conjugacy we need comes from a pair of commuting Ising models with simultaneous modular inversion and cyclic orbifold reversal.** We assume no triality transformation on Moonshine, no symmetric action on a four-group, no comparison of three neighbors, and no assumption about the size or simplicity of the full group.

The decisive fact is that the defining sign is conjugate to another symmetry which, in the original coordinates, negates sixteen of the 24 coordinates up to overall sign. If those two signs act identically on a normal subgroup, every symmetry preserving the original lattice presentation must act trivially on it.

This is a short variation on the [two-Ising argument](Two-Ising-vectors.md). The group methods have close precedents, including [Carnahan, §§4.2–4.4](https://arxiv.org/pdf/2206.15391#page=17). [Griess and Lam, Lemma A.1](https://arxiv.org/pdf/1103.1414#page=25) already prove the needed conjugacy, and more, in the Shimakura construction by another method. Their §§4.12–4.14 also use finiteness of a set of Ising vectors, in a positive real form and with a frame stabilizer. Here we use isolation over the complex numbers and the centralizer of one involution. I make no priority claim. The interest is in which facts about the vertex algebra suffice.

## 1. What we take from the lattice

Construct $`W`$ by the inversion orbifold of the Leech lattice $`\Lambda`$. It is strongly rational, holomorphic, has central charge 24 and has no currents. These facts can be obtained directly by [cyclic orbifold theory](https://arxiv.org/abs/1507.08142). The lattice has no roots, inversion negates the currents and the twisted sector starts at weight $`24/16`$. No global group theorem is needed. Write $`G=\operatorname{Aut}(W)`$ over the complex numbers. Let $`z`$ be the sign distinguishing the inherited algebra $`V_\Lambda^+`$ from the added integral twisted states.

Use the classical **local** calculation


```math
C=C_G(z),\qquad Q\triangleleft C,\qquad
 Q=2_+^{1+24},\qquad Z(Q)=\langle z\rangle,\qquad C/Q=Co_1 .
```


Here $`Co_1`$ is simple and acts faithfully and irreducibly on $`Q/\langle z\rangle=\Lambda/2\Lambda`$. See [Griess and Lam, §3](https://arxiv.org/pdf/1103.1414#page=16), [Lam and Shimakura, Theorem 4.13 and Lemma 5.17](https://arxiv.org/pdf/0810.5395#page=18) and [Carnahan, Theorem 4.4 and Lemma 4.5](https://arxiv.org/pdf/2206.15391#page=17).

For clarity about independence, the centralizer comes from the original lattice. A centralizing map restricts to $`V_\Lambda^+`$ with kernel precisely the two signs, by irreducibility and the nonzero product of two odd states. These restrictions lift to the lattice since the missing module $`V_\Lambda^-`$ is preserved. It is distinguished among the four modules over the fixed algebra by its bottom weight one. Their bottom weights are zero, one, $`3/2`$ and two. Conversely lattice lifts normalizing inversion preserve the isomorphism class of the unique twisted module and its integral part. In both directions the lift across the two-piece extension requires just rescaling one isomorphism, since the square product has fusion multiplicity one. Modulo lattice characters and inversion, the action is the lattice isometry group modulo its center. The binary characters lift on the added sector through the central extension with commutator given by lattice pairing modulo two, from the original inversion-twist construction. This explains why only the local input is needed.

We record two consequences. Every nontrivial normal subgroup of $`C`$ contains $`z`$. Otherwise its intersection with $`Q`$ would be trivial by the commutator pairing, so it would centralize $`Q`$, impossible by faithfulness and the center calculation. Every normal subgroup of $`C`$ meeting the outside of $`Q`$ is all of $`C`$. Its image fills the simple quotient. Its commutators with $`Q`$ span the binary module, since their span is invariant and nonzero by faithfulness. It already contains $`z`$, so it contains $`Q`$. In particular, **any action of $`C`$ in which $`z`$ and one element outside $`Q`$ act alike is trivial**.

## 2. One conjugate outside the binary character group

Use two disjoint Golay octads in the usual coordinate construction of the Leech lattice. For instance two pairs of disjoint blocks of a sextet give such octads. On each octad sits a copy of $`\sqrt2 E_8`$. In the inversion-fixed algebra take the standard real Ising vector for each copy. The two factors commute because the supports are orthogonal. The required facts are local lattice calculations in [Lam and Shimakura, §3, Lemma 4.6 and Proposition 4.12](https://arxiv.org/pdf/0810.5395#page=12).

Here is the local check, to fix the normalization. In either eight-space $`E`$, let $`X`$ sum the 240 momentum states at the scaled roots, counting each once. Choose multiplicative lifts on $`\sqrt2 E_8`$. Its pairings are even, so the standard central extension by signs splits there. Norms are divisible by four, so the standard inversion sends those lifts to their inverses. Opposite states pair to one and the sum is real in the compact form. With $`\omega_E`$ the rank-eight stress, take


```math
e=\omega_E/16+X/32 .
```


In the weight-two product $`X_1 X=120\omega_E+56X`$. Opposite pairs give the first term by summing their oscillator squares, using root symmetry and the trace. Explicitly $`\sum_r rr^t=120I`$, and each ordered root contributes half its square after the derivative terms cancel. For any scaled root $`s`$ the ordered decompositions $`s=r+(s-r)`$ correspond to $`(r,s)=2`$. Of the 240 roots exactly 56 qualify, using $`\sum_r(r,s)^2=480`$ and removing the two values $`\pm4`$. The remaining possible values are zero and $`\pm2`$. All contributions have the same positive sign by the chosen lifts. Thus $`e_1e=2e`$ and $`\|e\|^2=1/4`$. In the inversion-fixed lattice algebra, weight one vanishes. Skew symmetry gives the Virasoro relations, and positivity there gives the simple unitary charge-half model. The copies commute by orthogonal support.

An Ising sign acts by minus one on sectors with highest weight $`1/16`$ and by plus one on the sectors of weights zero and $`1/2`$. It preserves multiplication by the Ising fusion rules. In the lattice theory the two signs project to reversal of the respective eight coordinates. Indeed the sign is $`\exp(16\pi i e_1)`$ by the three allowed weights. On the lattice currents $`e_1`$ acts as $`1/16`$ on its eight-space and zero off it, since a nonzero momentum cannot contribute on that grade. Their restrictions on the fixed algebra are the same as the restrictions of the corresponding Ising signs calculated in $`W`$, since the decomposition there is intrinsic. Each commutes with $`z`$, which fixes its defining vector. Their product


```math
y=\tau_1\tau_2
```


therefore belongs to $`C`$ and maps to reversal of sixteen coordinates modulo global reversal. In particular $`y\notin Q`$.

We claim that **$`y`$ is conjugate to $`z`$ in $`G`$**. This gives a symmetry that cannot preserve the original division into inherited and added states. Here is the entire modular argument.

Restriction to the tensor product of the two Ising models is completely reducible by regularity. The complement is the full stress minus both Ising stresses. It commutes with each of them by orthogonality and the weight-two identities. In particular $`e_1\omega=2e`$, $`e_2\omega=0`$, $`e_3\omega=\langle e,\omega\rangle\mathbf1=\mathbf1/4`$, and $`e_0\omega`$ is the derivative of $`e`$.

Give the two Ising energies and the complementary charge-23 energy independent variables $`r,s,t`$ in the upper half-plane. Include each usual cylinder shift. The vacuum trace decomposes as


```math
Z(r,s,t)=\sum_{i,j}\chi_i(r)\chi_j(s) B_{ij}(t).
```


The three Ising characters are ordered by highest weights $`0,1/2,1/16`$. Each $`B_{ij}`$ counts the corresponding multiplicity spaces with their remaining energy. The three energies are nonnegative. Indeed on a simultaneous Ising top of ambient grade at least two the two Ising energies sum to at most one. This leaves a positive complementary energy, constant throughout its Ising module. The vacuum has zero complementary energy. This argument needs only the ordinary restriction to the two rational Ising factors. Normal convergence follows by comparison with the ordinary trace at the least imaginary part. [Krauel and Miyamoto, Theorem 1 including its final clause](https://arxiv.org/pdf/1501.00124#page=4) therefore gives simultaneous inversion, applied to the vacuum. The complementary algebra need not be rational.

Here $`W`$ is holomorphic and the scalar for inversion is one by evaluation at the ordinary fixed point. The three characters are independent by their leading powers. With two independent variables all nine products are independent. Their classical inversion matrix is $`S\otimes S`$ for


```math
S=\tfrac12\begin{pmatrix}1&1&\sqrt2\\1&1&-\sqrt2\\\sqrt2&-\sqrt2&0\end{pmatrix}.
```


Consequently the coefficient column $`B`$ transforms by the same matrix. Inserting $`y`$ multiplies by $`D\otimes D`$, where $`D=\operatorname{diag}(1,1,-1)`$. Direct multiplication gives $`SDS`$ equal to the permutation $`P`$ exchanging zero and $`1/2`$. Return to one variable. The transformed trace with $`y`$ inserted is


```math
\sum_{i,j}\chi_{Pi}(t)\chi_{Pj}(t)B_{ij}(t).
```


This is a positive count. The vacuum moves up by one. Every other top originally starts at weight at least two and moves down by at most one. The new lowest weight is therefore exactly one.

[Twisted modularity](https://arxiv.org/abs/q-alg/9703016) identifies this series up to scalar with the $`y`$-twisted character. The bottom weight gives positivity and type zero. In the cyclic orbifold by $`y`$, currents now exist and all are in the added piece. Their bracket vanishes since it would be an inherited current. By [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3) the orbifold is Leech. Its reverse sign negates every current. Such a lift of inversion is unique up to conjugation by a lattice character. Use [cyclic reversal](https://arxiv.org/pdf/1507.08142#page=21). After transporting the fixed algebra, the two integral nonvacuum choices are distinguished by which has currents. The current-free extension is unique by the same rescaling argument as in §1. This gives an identification of $`W`$ with the original construction taking $`y`$ to $`z`$. This proves conjugacy. The conjugating automorphism is necessarily outside $`C`$, since $`z`$ is central in $`C`$ and $`y`$ differs from it.

## 3. Why that one conjugacy is enough

**Finiteness.** Each Ising vector in weight two is an isolated solution of $`x_1x=2x`$ over the complex numbers. The linearized equation for a nonzero variation would require an eigenvector of first energy one. This is impossible in all three irreducible Ising modules, including the vacuum module whose level one vanishes. A finite-dimensional algebraic set has only finitely many isolated points. Therefore $`y`$ has finite orbit since its defining pair does. Its centralizer is conjugate to the finite group $`C`$, so $`G`$ is finite.

**Simplicity.** Take $`N`$ normal in $`G`$. If $`N\cap C=1`$, conjugation by $`z`$ has no nonidentity fixed point on $`N`$. Hence it sends every element to its inverse. Indeed $`x\mapsto x^{-1}x^z`$ is injective, thus surjective, and $`z`$ inverts every value. The same holds for $`y`$ by conjugacy. Once again §1 forces the action of $`C`$ on $`N`$ to be trivial. Thus $`N=1`$.

Otherwise $`N\cap C`$ contains $`z`$, hence $`N`$ contains $`y`$ by conjugacy. Section 1 gives $`C\subset N`$. Take a Sylow 2-subgroup $`T`$ of $`C`$. It contains $`Q`$ and its center is exactly $`\langle z\rangle`$, since the centralizer of $`Q`$ in $`C`$ is that center. Thus $`N_G(T)\subset C`$. A larger 2-subgroup containing $`T`$ would enlarge its normalizer, impossible. So $`T`$ is Sylow in $`G`$ and in $`N`$. Conjugacy of Sylow subgroups in $`N`$ gives $`G=N N_G(T)=N`$.

This proves finiteness and simplicity. The conjugates of $`y`$ alone generate the group by normality. The same argument proves generation by the [half-period evolutions](HairReturns.md) taken over all Leech presentations. These generate a nontrivial normal subgroup since conjugation transports presentations. For the version using intrinsic minimizing splits, one needs the separate sparse-spectrum identification. Naming the group uses the classical Monster identification. No group order or universal uniqueness assertion is part of this deduction.

## What “without triality” means here

Only one extra conjugacy is used. The two involutions commute, so a four-group exists. The proof never needs their product to be conjugate to either one, an action permuting three signs, an order-three map, or a four-group orbifold. If one wishes to avoid even two commuting conjugate involutions, that would be a stronger requirement. The method leaves open the selection problem of why to require this particular theory. The [independent check](HairNoThreeReview.md) discusses scope and dependencies. A second independent AI reader also found no gap and suggested clarifying the role of regularity and cyclic reversal. Human review is outstanding.
