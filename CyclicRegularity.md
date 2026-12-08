# Cyclic regularity for a holomorphic source

Private proof for review. This is the holomorphic cyclic case of [Carnahan–Miyamoto, Corollary 5.25](https://arxiv.org/pdf/1603.05645#page=34). The purpose of this proof is to start exactly where [CyclicFinite.strong_copy](VOAProof/CyclicDescent.lean) stops. The main point is that the neutral part can be understood *before* one knows semisimplicity or rigidity. A smaller fixed algebra in the induction always means a smaller **group**, so the holomorphic source never changes.

**Claim.** If $V$ is strongly rational and holomorphic, and $s$ has finite order $n$, then $U=V^s$ is strongly rational.

### Inputs below regularity

$U$ is simple, self-contragredient, of CFT type and $C_2$-cofinite. For cofiniteness see [Miyamoto, Theorem 1](https://arxiv.org/pdf/1306.5031#page=2), applicable to this simple cofinite CFT-type source and finite cyclic group. All four conclusions have also been proved locally in Lean. Write $\mathcal C$ for the grading-restricted generalized $U$-modules.

1. This is a finite abelian vertex tensor category. Every finitely generated weak module belongs to it. See [McRae, Lemma 2.10 and §2.3](https://arxiv.org/pdf/2108.01898#page=16) for precisely these consequences of the Huang and HLZ theory for nonnegatively graded cofinite VOAs. Tensor maps represent logarithmic intertwining operators. Tensoring preserves epimorphisms, since precomposing an intertwiner on either variable by a surjection is injective on intertwiner spaces. We will never tensor an injection and presume the result injective.
2. With prime denoting restricted contragredient, we have
   $$
   \operatorname{Hom}(PQ,\mathbf1)\simeq\operatorname{Hom}(P,Q').
   $$
   Indeed the contragredient intertwiner has inputs $P,\mathbf1'=\mathbf1$ and output $Q'$. Use [HLZ II, Proposition 3.46](https://arxiv.org/pdf/1012.4196#page=31) and the right unit. The contragredient is exact and involutive by finite-dimensional generalized weight spaces. This is all the duality needed.
3. For any intermediate fixed theory $B$, including $V$, its ordinary products make it a commutative algebra object, and local $B$-module objects are grading-restricted generalized modules for that VOA. Use [Creutzig–Kanade–McRae, Theorem 3.42 and Proposition 3.48](https://arxiv.org/pdf/1705.05017#page=72). The conformal vector is shared, $B$ is purely even, integrally graded and belongs to the full category just described. A map of these VOA modules preserves the restricted $U$-action. The free action on $BZ$ is multiplication on the first factor. It is local whenever $B$ centralizes both itself and $Z$, by the hexagons. This use of induction requires no exactness on the left.

### Proof by induction on the order

Order one is given. Let $n>1$. Set $A_j=V^{s=e(-j/n)}$, $e(t)=\exp(2\pi it)$, so $A_0=\mathbf1$. As in [CyclicTable, §1](CyclicTable.md), weak associativity and simplicity imply that products of nonzero states are nonzero as fields. Thus the occupied indices form a subgroup, which is the full cyclic group by exact order. The actual product maps $A_jA_k\to A_{j+k}$ are nonzero.

**The horizontal objects are invertible.** Put $X=A_j$, $Y=A_{-j}$, $D=XY$. The opposite products $a:XY\to\mathbf1$ and $b:YX\to\mathbf1$ satisfy
$$
a\otimes1_X=1_X\otimes b,\qquad b\otimes1_Y=1_Y\otimes a
$$
by associativity and the unit actions, suppressing coherence. Hence $a\otimes1_D=1_D\otimes a$. As the unit is simple, $a$ is epi. For its kernel $k:K\to D$ precompose the equality with $k\otimes1_D$. It gives
$$
0=k(1_K\otimes a).
$$
Cancel the epi on the right. Thus $k=0$ and $a$ is an isomorphism. This is where a premature appeal to a section would fail. Invertibles are simple, so all the multiplication maps are now isomorphisms. Only $A_0$ is the unit, by the unique weight-zero line of $V$. Put $h=A_1$ and $H=\langle h\rangle$, of order $n$.

**Grade every object.** Double braiding with $h$ on $hZ$ equals $1_h\otimes m_Z$ for a unique natural automorphism $m$ of the identity, since tensoring by $h$ is fully faithful. By the hexagons double braiding with $h^j$ is $1_{h^j}\otimes m_Z^j$. In particular $m^n=1$. Split its eigenspaces in the abelian category, with grade $i$ for eigenvalue $e(i/n)$. On products of homogeneous objects the grades add by the other hexagon, pulling the inner scalar out of the crossing. Morphisms preserve grades and subquotients inherit them. All of $H$ is neutral since its twists are trivial and it is closed under products (balancing).

**Neutral objects are semisimple sums of $H$.** For neutral $Z$, the free $V$-module $VZ$ is local. Hence it is a sum of copies of $V$ by regularity and holomorphicity of the source. The unit summand exhibits $Z$ as a direct summand on restriction. Each copy of $V$ restricts to a sum of $H$, proving the assertion.

The occupied grades form a subgroup. Indeed a nonzero homogeneous $P$ has an evaluation $PP'\twoheadrightarrow\mathbf1$ by the pairing in input 2, so the opposite grade occurs. For any nonzero $Q$ we obtain $PP'Q\twoheadrightarrow Q$, so $P'Q\ne0$. This proves closure under differences. Write $d$ for the order of this subgroup.

**If $d<n$, descend from a smaller group.** Every object centralizes $h^d$. Put
$$
B=\bigoplus_{d\mid j}A_j=V^{s^{n/d}}.
$$
The acting element on the right has order $d$. By induction $B$ is regular, including the case $B=V$ when $d=1$. For any epimorphism $f:P\to Q$, the induced map $1_B\otimes f$ is an epimorphism of local modules and splits by regularity. Restrict its section to $U$, insert $Q$ in the unit summand of $BQ$ and project $BP$ onto $P$. This gives a section of $f$, since the induced map is diagonal on the displayed direct sum. Thus $\mathcal C$ is semisimple in this case.

**If $d=n$, one translation generates every grade.** Choose a simple grade-one object $x$ by finite length. Its contragredient $x'$ is simple of grade minus one. The translates $h^jx$ are pairwise distinct by balancing, since their twists are $e(j/n)\theta_x$ and a simple has scalar invertible twist. The product $xx'$ is neutral and hence already semisimple. For $a\in H$,
$$
\dim\operatorname{Hom}(xx',a)
 =\dim\operatorname{Hom}((a^{-1}x)x',\mathbf1)
 =\dim\operatorname{Hom}(a^{-1}x,x)
 =[a=\mathbf1].
$$
Thus $xx'\simeq\mathbf1$. Braiding gives the other inverse. Translation by powers of $x$ carries each grade equivalently to the neutral one. Again $\mathcal C$ is semisimple.

Finally every simple generalized module is ordinary, since the nilpotent part of $L_0$ commutes with modes and has nonzero kernel. Every weak module is a sum of its cyclic submodules. Each cyclic submodule belongs to $\mathcal C$ by input 1, so the whole weak module is a sum of ordinary simples, hence a direct sum of simples. This proves regularity and closes the induction.

### Scope, checks and further shortcuts

* We never infer that a tensor product is nonzero from its two factors alone. The proof uses an epimorphism onto the vacuum and preservation of epimorphisms. The kernel argument uses a composite with a tensor of an injection, without canceling that tensor. Semisimplicity of the neutral category applies to the actual generalized product $xx'$.
* A shortcut in applications with an independently supplied generator twist is to show one constituent has primitive monodromy by its nonzero fractional action. This would give $d=n$ directly. For arbitrary admissible turns a universal condition on samples supplies no existence, so the induction case matters.
* After regularity the [cyclic table argument](CyclicTable.md) applies. Its positivity-first variant can also reuse the neutral calculation here. We make no claim that the proper-subgroup case occurs. Indeed nondegeneracy after regularity rules it out.
* **Lean boundary.** The initial strong finiteness and cyclic cofiniteness are checked. The next substantial import needed for this route is the logarithmic tensor structure on generalized modules of an arbitrary strongly finite base, including associativity with the given products and recognition of local induced actions. Ordinary semisimple modules alone would assume away the central step. This is a paper reduction, pending independent review and a source-level audit of what is available.
