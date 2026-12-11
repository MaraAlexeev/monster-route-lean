# How two Ising models recover the Leech lattice

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for review, 9 December 2026.*

A shortest line of the Leech lattice gives two commuting copies of the Ising model. Here is a converse worth considering. Given just two such copies in a theory with no currents, one can recover a Leech lattice and a shortest line in it. Different choices of the pair can give different involutions of the same algebra, each presenting it as a Leech orbifold. The group fixing one such involution is built from Conway’s group. Moving between choices is what makes the full symmetry group larger. Three Ising vectors suffice to see why it is simple.

The numerical reason the argument starts is

```math
\frac12+\frac12=1 .
```

The two halves are the weights of the Ising fermions. Neither fermion has to be present in the original theory. Modular inversion puts their product in a twisted sector. The switched vacuum supplies one current. In the situation below the existence of that one current forces twenty-four.

## Recognition and the marked pair

[Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) already proves that two mutually orthogonal Ising vectors identify Moonshine under the hypotheses below. Their argument also passes through the Leech lattice. Here we examine how the given pair determines a grading sign and a shortest lattice line, and give a derivation using one-point insertions.

Let $`V`$ be a strongly rational holomorphic complex vertex operator algebra of CFT type at central charge 24, with $`V_1=0`$. Suppose that two weight-two Ising vectors $`e,f`$ generate commuting copies of the simple Virasoro algebra $`I=L(1/2,0)`$, so together they generate $`I\otimes I`$. Their sum is the conformal vector of this subalgebra. The remaining central charge is 23.

**Claim.** Put $`z=\tau_e\tau_f`$, the product of the two Miyamoto involutions. Then $`z`$ has order two. Its cyclic orbifold is the Leech lattice theory. Under the reverse orbifold identification, $`(V,z)`$ is Moonshine with its Leech grading sign. The unordered pair $`\{e,f\}`$ picks out a shortest line of that Leech lattice.

As a consequence, among theories with no currents and a pair of commuting Ising factors, take the least positive central charge. Holomorphicity makes the charge a multiple of eight. At eight and sixteen all the theories have currents by Dong and Mason. The Leech construction below gives an example at twenty-four. The claim would therefore single out its isomorphism class without specifying a starting lattice, permitted paths, or a cost function.

Only the two Ising factors are assumed beyond the ambient hypotheses. They need not be supplied as part of a frame. We make no rationality assumption about their commutant. Commuting here means that the two Virasoro actions commute, a stronger hypothesis than commutation of the two group involutions.

## Where the current comes from

Use the three Ising labels $`0,\psi,\sigma`$ of lowest weights $`0,1/2,1/16`$. The [Miyamoto sign](https://doi.org/10.1006/jabr.1996.0023) is positive on $`0,\psi`$ and negative on $`\sigma`$. In the Ising modular matrix, conjugating this sign interchanges vacuum and fermion and leaves the spin label alone. Indeed

```math
S_I=\frac12\begin{pmatrix}1&1&\sqrt2\\1&1&-\sqrt2\\
 \sqrt2&-\sqrt2&0\end{pmatrix},\qquad
 S_I\,\mathrm{diag}(1,1,-1)\,S_I=
 \begin{pmatrix}0&1&0\\1&0&0\\0&0&1\end{pmatrix}.
```

Write $`P`$ for the resulting permutation in **both** slots. Let $`A_i`$ run over the nine simple modules of $`U=I\otimes I`$. Write $`b_i`$ for the character of the multiplicity space accompanying $`A_i`$ in $`V`$, graded by the remaining energy with the shift $`-23/24`$. Write $`\chi_i`$ for the character of $`A_i`$ shifted by $`-1/24`$. Then

```math
Z_V=\sum_i\chi_i b_i,\qquad
 Z_V(z;-1/\tau)=\sum_i\chi_{Pi}(\tau)b_i(\tau).                 \tag{1}
```

Here $`Z_V(z;\tau)`$ is the ordinary trace with $`z`$ inserted. The second identity is the key. The ordinary partition function alone does not distinguish the nine labels. For example the two ordered labels $`(0,\psi)`$ and $`(\psi,0)`$ have identical characters. We justify (1) with insertions below.

The vacuum in the original sum contributes at weight one in the new sum. Every other copy of an Ising module starts at total weight at least two, since the vacuum is unique and there are no currents. Switching labels lowers the starting weight by at most one. Every change of weight is a multiple of a half. All coefficients on the right are nonnegative.

It follows that the transformed trace has a nonzero constant term, no pole, and only half-integral powers. In particular $`z`$ cannot be the identity, since the ordinary holomorphic character is invariant under inversion and has a vacuum pole. Twisted modular invariance identifies the transformed trace up to a nonzero constant with the character of the unique irreducible $`z`$-twisted module. Thus the twist has lowest weight exactly one. This proves positivity and type zero before using the cyclic extension theorem.

## Why one current forces Leech

Form the order-two orbifold $`W`$ by adjoining the integral part of the twist to $`V^z`$. The current survives. The reverse sign $`s`$ fixes $`V^z`$ and negates the added space. Since $`(V^z)_1=0`$, every current of $`W`$ is odd. The bracket of two odd currents is even. Hence it vanishes.

The orbifold is again strongly rational and holomorphic. By the charge-24 theorem of [Dong and Mason](https://arxiv.org/pdf/math/0203005), a nonzero abelian current algebra forces $`W=V_\Lambda`$, with 24 currents. On these currents $`s`$ acts by minus the identity. It therefore lifts lattice inversion. Two such lifts differ by a lattice character and are conjugate by a square root of that character. Cyclic duality now recovers $`V`$ as the inversion orbifold of Leech, with $`z`$ its grading sign. This is the Frenkel–Lepowsky–Meurman algebra.

This identifies the **marked** algebra. Every commuting Ising pair gives the same conjugacy class of signs. Indeed choose identifications of the two reverse orbifolds with Leech carrying their reverse signs to the same inversion. Functoriality of the order-two extension, or uniqueness of its multiplication over the fixed algebra, gives an isomorphism preserving the grading. Composing two marked identifications gives an automorphism of $`V`$.

There is a numerical check on the argument. In the normalized type-zero convention the scalar in the transformed trace is one by [van Ekeren, Möller and Scheithauer (EMS), Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18), by summing the source axis. The normalization fixes the vacuum on that axis. The only contributions to weight one are the switched vacuum and copies of $`(\psi,\psi)`$ starting at total weight two. Consequently there are exactly **23** such copies, counted by their one-dimensional tops. The distinguished current accounts for the remaining dimension. In particular the action of the sum of the two Ising energy operators on these 24 states has eigenvalues one once and zero 23 times. To see the labels as well as the dimensions, repeat the same calculation with insertions from $`U`$. The twisted trace transformation has one common scalar for all insertions, determined by the vacuum insertion. In that comparison the integral part of the twisted module is precisely the odd summand of the reconstructed theory, and the nine tests below separate the labels.

## Proof of the modular identity

This is the step to check most closely. It uses only ordinary one-point modularity up to (1). In particular it does not posit a modular transformation law for the multiplicity spaces.

1. **Restriction.** The rational, regular Ising tensor product decomposes $`V`$ as a sum of its ordinary simples with multiplicity spaces. Equivalently the ambient nonnegative integer grading makes the restriction admissible. Let $`H=L^V(0)-L^U(0)`$. This commutes with $`U`$ and grades each multiplicity space. On an Ising top it is total weight minus the fixed top weight $`h_i`$. Its graded pieces are finite and bounded below. Each series $`b_i=\mathrm{tr}\,q^{H-23/24}`$ converges absolutely in the upper half-plane by comparison of the multiplicities with the graded dimensions of $`V`$.

2. **Same insertion, same weight.** The difference of the two stress tensors commutes with $`U`$. For clarity, for an Ising vector $`e`$ one has $`L^V(1)e=0`$ since $`V_1=0`$, and $`L^V(2)e=\mathbf1/4`$. The latter follows from the normalized invariant form, since $`(\omega,e)=(e,e)`$ by $`e_1e=2e`$ and invariance. The terms for translation and weight agree by the vertex subalgebra property and weight two. Higher terms vanish. Subtract the Virasoro action of $`e`$ and use commutation with $`f`$. The same calculation works for $`f`$. Thus on $`U`$ the ambient ordinary grading restricts to the intrinsic ordinary grading, and likewise for the square-bracket grading. Zero modes used in their trace functions agree, extended linearly for inhomogeneous insertions.

3. **Nine independent tests.** For $`u\in U`$ put $`F_i(u,\tau)=\mathrm{tr}_{A_i}o(u)q^{L^U(0)-1/24}`$, with $`q=\exp(2\pi i\tau)`$. The nine columns of these traces, as functions of the insertion at fixed $`\tau`$, have rank nine for generic $`\tau`$. Indeed the two commuting conformal elements act on the nine one-dimensional tops by the nine distinct ordered pairs of weights. Interpolate the nine delta functions by polynomials in these two elements of Zhu's algebra. Choose representatives $`u_j`$ in $`U`$. The defining top-space action of the Zhu product gives
   

```math
q^{-h_i+1/24}F_i(u_j,\tau)=\delta_{ij}+O(q).
```


   The determinant after this column scaling tends to one. The representatives need not be square-bracket homogeneous. We will apply the covariance identities weight by weight first.

4. **Tensor the matrices.** In one factor the three vacuum characters have distinct leading powers, so they determine the one-point inversion matrix. In the product use pure tensor insertions. Only the term preserving both separate degrees contributes to the trace of the zero mode, even though many terms can preserve total degree. The two one-point traces therefore multiply. Extend by linearity to mixed ordinary weights, and use additivity of bracket weights. This gives the tensor product matrix even for the two labels with equal characters.

5. **Cancel the tests.** Write $`F`$ as a row, $`b`$ as a column, $`S=S_I\otimes S_I`$, and $`D`$ for the diagonal product of the two signs. The ambient ordinary trace with insertion $`u`$ is $`Fb`$ and its twining trace is $`FDb`$. For bracket weight $`k`$, Zhu inversion sends $`F(u,-1/\tau)`$ to the expression $`\tau^k F(u,\tau)S`$, since the Ising matrix is symmetric. On the holomorphic ambient theory the same law has the scalar one, as is seen by taking the vacuum at $`\tau=i`$. Cancel $`\tau^k`$. This gives
   

```math
F(u,\tau)\big(S b(-1/\tau)-b(\tau)\big)=0 .
```


   Now extend linearly in $`u`$. The nine independent tests give $`b(-1/\tau)=S b(\tau)`$ first on an open set and then everywhere by holomorphy. Apply this to the twining trace with vacuum insertion. The matrix $`SDS`$ is precisely $`P`$, proving (1).

The use of the actual twisted module after (1) is [Dong, Li and Mason](https://arxiv.org/abs/q-alg/9703016), also stated in [EMS, Theorem 2.3](https://arxiv.org/pdf/1507.08142#page=5). The extension and reverse move use EMS §§5–6. Fixed regularity is available by [Carnahan and Miyamoto](https://arxiv.org/abs/1603.05645). For ordinary one-point covariance and the top algebra see [Zhu](https://doi.org/10.1090/S0894-0347-96-00182-8).

## What the pair remembers

Here is a direct way to see a shortest line, suggested by the independent review. In the recovered current space take the 23-dimensional kernel $`H`$ of $`(e+f)_1`$. The operator is self-adjoint with two distinct eigenvalues. Hence $`H`$ is nondegenerate and $`H^\perp`$ is a line. Each $`t\in H`$ is a vacuum top in both small factors. Thus $`e_n t=f_n t=0`$ for $`n\ge0`$, including the translation modes. By skew symmetry $`t_n e=t_n f=0`$ in the same range.

Look in the reconstructed Leech lattice theory. The zero modes of $`H`$ allow only charges on the line $`H^\perp`$. Its positive modes act by contraction and exclude oscillators in the other 23 directions. Both Ising vectors lie in the inversion-fixed algebra, since their signs fix each other. At weight two the even oscillators on one line give just one vector, the oscillator square. There are no roots. To fit **two** independent vectors the line must also carry a charge of norm four.

This charge is unique up to sign. Its even combination with the opposite charge completes the two-dimensional space. The explicit [commuting line vectors of Lam and Shimakura, Theorem 3.1](https://arxiv.org/pdf/0810.5395#page=6), form a basis. For the product $`x_1y/2`$ they are the coordinate idempotents. The only pair of nonzero orthogonal idempotents is that pair up to order. This also follows from their Theorem 5.10 and Proposition 5.13.

In a standard choice of lattice signs these are


```math
e^\pm_\alpha=\frac1{16}\alpha(-1)^2\mathbf1
             \ \pm\ \frac14(\mathrm e^\alpha+\mathrm e^{-\alpha}).
```


They commute. Their sum is the stress tensor of that one lattice direction. Conversely their signs on Moonshine multiply to $`z`$ by Lemma 5.14 of the same paper, or by (1) and the fact that they agree on the fixed algebra. In the recovered Leech theory the zero mode of their sum on the currents is the orthogonal projection onto the chosen line. It has multiplicities one and 23, just as predicted by the switched character. Thus for **one fixed Leech sign** there are exactly $`196560/2=98280`$ unordered pairs, one per shortest line. The count is per sign.

## Why the symmetry grows, and why it is simple

Start now from the other end. The Leech lattice exists independently of the Monster. Invert it. No currents survive and the twist starts at $`24/16=3/2`$, so the resulting holomorphic algebra $`M`$ satisfies $`M_1=0`$. Its fixed algebra contains the two Ising vectors just displayed. Thus our hypotheses have an example.

Write $`G=\mathrm{Aut}(M)`$ and fix the Leech sign $`z`$. We use the classical **local** calculation


```math
C=C_G(z),\qquad Q\triangleleft C,\quad
 Q\cong 2_{+}^{1+24},\quad Z(Q)=\langle z\rangle,\quad
 C/Q\cong \mathrm{Co}_1.
```


Here $`Q`$ is extraspecial and the quotient acts faithfully and irreducibly on $`Q/\langle z\rangle\cong\Lambda/2\Lambda`$. This is the symmetry visible while retaining one Leech construction. The signs of lattice charges lift on the twisted ground space to a finite Heisenberg group. The commutator records the lattice pairing modulo two, and inversion is factored out of the lattice isometry group. For the local calculation see [Griess and Lam, §3](https://arxiv.org/pdf/1103.1414#page=16), [Lam and Shimakura, Theorem 4.13 and Lemma 5.17](https://arxiv.org/pdf/0810.5395#page=18) and the local normal-subgroup argument in [Höhn and Seysen, Lemma 5.5](https://arxiv.org/pdf/2508.01037#page=25). We use the simplicity of Conway's $`\mathrm{Co}_1`$. For the extraspecial commutator and the actual centralizer see also [Carnahan, Theorem 4.4 and Lemma 4.5](https://arxiv.org/pdf/2206.15391#page=17). His Lemmas 4.8–4.11 give closely related group arguments. We assume neither simplicity nor the order of $`G`$.

**Finiteness.** There are finitely many Ising vectors. In the finite-dimensional algebra $`M_2`$ the equation $`x_1x=2x`$ has invertible derivative $`2(e_1-1)`$ at each Ising solution $`e`$. Eigenvalue one is absent in the three Ising representations, since the vacuum has no level one. Thus every such point is an isolated component of an algebraic set. Since $`z`$ is the product of two Ising signs, its conjugacy class is finite. Its centralizer $`C`$ is finite by the local calculation. Hence $`G`$ is finite.

**The triangle.** Choose an octad of the binary Golay code in the usual Leech coordinates. On those eight positions sits a copy $`E`$ of $`\sqrt2 E_8`$. Choose a norm-four vector $`\alpha`$ supported on two positions outside the octad, for instance $`(4,4,0,\ldots,0)/\sqrt8`$ with the indicated support. Take three Ising vectors in $`V_\Lambda^+`$,


```math
a=e^+_\alpha,\qquad b=e^-_\alpha,\qquad c=e_E .
```


The last is the standard $`E_8`$ Ising vector in $`V_E^+`$. The first two commute with it by perpendicular support. We use only the following local action formulas from [Lam and Shimakura, Proposition 3.2, Lemma 4.6 and Proposition 4.12](https://arxiv.org/pdf/0810.5395#page=12). The two line signs act on the fixed algebra by lattice characters. The $`E_8`$ sign projects to the isometry negating the octad and fixing its complement.

Label the sides by the products of their endpoint signs.


```math
\begin{array}{c|c|c}
 \text{side}&\text{sign in }C&\text{image in }\mathrm{Co}_1\\ \hline
 ab&z=\tau_a\tau_b&1\\
 bc&u=\tau_b\tau_c&\text{octad sign change}\\
 ca&v=\tau_c\tau_a&\text{octad sign change}
 \end{array}
```


<!-- TRIANGLE -->

The three Miyamoto involutions commute because they fix each other's defining vectors. Thus $`zuv=1`$. Every side gives a Leech sign by the recognition argument. In particular all three are conjugate in $`G`$. But $`u`$ and $`v`$ lie outside $`Q`$, since changing eight signs is nontrivial even modulo global inversion.

The algebra can carry the original grading sign to one which, in the original lattice coordinates, reverses eight directions. No symmetry preserving the original grading can do that.

**Simplicity.** First record two properties of $`C`$. Every nontrivial normal subgroup of $`C`$ contains $`z`$. Indeed, if it misses the center of $`Q`$, it intersects $`Q`$ trivially by the extraspecial commutator and must centralize $`Q`$, impossible since $`C_C(Q)=\langle z\rangle`$. Also a normal subgroup reaching outside $`Q`$ is all of $`C`$. Its image fills the simple quotient, its commutators with $`Q`$ fill $`Q/\langle z\rangle`$ by irreducibility, and it contains $`z`$.

Let $`N`$ be normal in $`G`$.

* If $`N\cap C=1`$, conjugation by each of $`z,u,v`$ has no nonidentity fixed point on $`N`$. Every such involution acts by inversion. Indeed $`x\mapsto x^{-1}x^z`$ is injective and hence onto, and $`z`$ inverts every value. But three inversions multiply to inversion, while $`zuv=1`$. Thus inversion on $`N`$ is the identity, and fixed-point-freeness forces $`N=1`$.
* Otherwise $`N`$ contains $`z`$, hence also $`u`$ by conjugacy. The second property gives $`C\le N`$. Take a Sylow 2-subgroup $`P`$ of $`C`$. It contains $`Q`$, so $`Z(P)=\langle z\rangle`$ and $`N_G(P)\le C`$. Therefore $`P`$ is Sylow in $`G`$ as well, since a proper subgroup of a finite 2-group is properly contained in its normalizer. It is then Sylow in $`N`$. The Frattini argument gives $`G=N N_G(P)=N`$.

This proves simplicity. The classical identification of the full automorphism group of the inversion extension with the historical Monster supplies its name. See [Höhn and Seysen, Theorems 2.16 and 5.7](https://arxiv.org/pdf/2508.01037). No computation of its exact order is offered here.

See also the [independent AI review](Ising-referee-private.md), the second derivation (additional notebook, Trace-276.html) and the [recognition criterion using only three commuting involutions](Three-involutions.md).

## What to challenge

The main points for independent review are the use of all one-point insertions in (1) when the commutant is unknown and the identification of the shortest line attached to the pair. The triangle then combines established lattice facts with elementary group theory. Compare [Griess and Lam, Appendix A](https://arxiv.org/pdf/1103.1414#page=25) on conjugate involutions and [Höhn and Seysen, Lemmas 5.3–5.5](https://arxiv.org/pdf/2508.01037#page=24) on the group argument. The normal-subgroup ideas have clear precedents. No claim of priority is intended.

One Ising factor alone would move the vacuum to weight $`1/2`$, which would be discarded in an integral extension. The pair puts it at exactly the first weight where a Lie algebra can occur. The ambient hypothesis $`V_1=0`$ does two jobs. It prevents the switched spectrum from dropping too low, and it forces the new Lie algebra to be abelian.

At charges 8 and 16 the holomorphic theories already have currents. Thus 24 is the first possible positive central charge in this setting. The unresolved general question is particularly concrete in this formulation. **Must every strongly rational holomorphic theory at charge 24 without currents contain two commuting Ising vectors?** Given the argument above this is equivalent to unrestricted Moonshine uniqueness in this class, since the Leech construction supplies such pairs.
