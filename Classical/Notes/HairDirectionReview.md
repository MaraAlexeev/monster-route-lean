# Keeping the stress of every current direction

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private independent review. The claim passes, with uniqueness up to unitary conjugacy. There is a shorter obstruction that treats every possible Lie algebra at once. The compact Galois argument works with the stated PCT assumption. An elementary alternative below also describes every smaller choice.

## Precise result

Let $`V`$ be a unitary strongly rational holomorphic bosonic VOA of positive central charge, with $`V_1\ne0`$. Require a complex conformal subalgebra $`U`$ with the same stress tensor, stable under the ambient PCT, such that


```math
U_1=0,\qquad Q(x)=x(-1)^2\mathbf1\in U\quad\text{for every real current }x.
```


Real currents here span a real form of $`V_1`$. Either convention for Hermitian versus skew-Hermitian currents works. The normalized one-direction stress is $`Q(x)/(2B(x,x))`$, where $`x(1)y=B(x,y)\mathbf1`$. On nonzero real directions this normalization is harmless. Polarization and complex linearity give the condition for all complex $`x`$.

The least possible $`c`$ is **24**. At this charge $`V`$ is the Leech lattice VOA. Every eligible $`U`$ lies in the fixed algebra of some unitary lift of lattice inversion. The inclusion-maximal choices are exactly those fixed algebras. As embedded pairs they form one unitary conjugacy class, represented by $`(V_\Lambda,V_\Lambda^+)`$. The criterion needs neither a count of retained states nor an assumed symmetry of $`U`$.

## One trace rules out every other source

Use unshifted VOA products, so $`Q(x)_{(2)}Q(b)`$ is the third-pole coefficient and has weight one. It must vanish. Normal ordering gives


```math
Q(x)_{(2)}Q(b)=2[x,\,2B(x,b)b+[[x,b],b]].
```


Indeed $`x(1)Q(b)`$ is the vector inside the outer bracket by the affine commutator. Also $`x(2)Q(b)=B([x,b],b)\mathbf1=0`$ and higher modes vanish by weight. In the normal product $`:xx:`$ only $`x(1)x(0)+x(0)x(1)`$ survives, and the modes commute.

Take the coefficient of $`t`$ at $`x=b+t y`$. Writing $`D=\operatorname{ad} b`$ gives


```math
D^3=2B(b,b)D.
```


Choose regular $`b`$ in a Cartan with $`B(b,b)\ne0`$. This is possible since $`V_1`$ is reductive and its invariant current form is nondegenerate on the Cartan. Write $`d=\dim V_1`$ and $`r=\operatorname{rank} V_1`$. Then $`D`$ is diagonalizable with kernel of dimension $`r`$. On its image $`D^2=2B(b,b)I`$, whence


```math
\kappa(b,b)=\operatorname{Tr}D^2=2B(b,b)(d-r).
```

It suffices to examine $`c\le24`$, since the Leech example below works. [Dong–Mason, §2, especially (2.4), (I), (II) and Corollary 2.3](https://arxiv.org/pdf/math/0203005#page=5) give $`8\mid c`$, $`r\le c`$, and $`\kappa=2(d/c-1)B`$ in precisely this normalization. Comparing gives


```math
(c-1)(d-r)=r-c.
```


The left side is nonnegative, the right side nonpositive. Hence **$`d=r=c`$**. This includes the possible rank-one objection automatically. Neither positive affine levels nor the list of Lie algebras at 24 enters.

Equivalently, the zero mode of the normalized directional stress acts on currents by


```math
L^b(0)y=\frac{2B(b,y)b+D^2y}{2B(b,b)}.
```


This follows from the same normal product. Its trace counts the direction itself and every moving current once, giving $`1+d-r`$. The modular trace formula gives $`d/c`$. These counts can agree only at full abelian rank.

By [full-rank recognition, Dong–Mason, Corollary 4](https://arxiv.org/pdf/math/0201318#page=3), $`V`$ is an even unimodular positive lattice theory. There can be no roots, since the Cartan exhausts weight one. Equivalently [Dong–Mason, Lemma 2.1 and Theorem 3(b)](https://arxiv.org/pdf/math/0203005) give dimensions 248 and 496 at charges 8 and 16, and identify the abelian rank-24 case with Leech. Thus only Leech survives.

The proposed root-vector proof works too, provided $`b`$ is *generic*. Regularity alone need not leave the chosen root nonzero on $`b^\perp`$. For example in rank two one can accidentally choose $`b`$ parallel to its dual and regular. For generic $`b`$, $`x=h+y`$ as proposed gives exactly $`2\alpha(b)^2\alpha(h)y`$. Polarization justifies the complex root vector even when the original test uses real directions.

## Lattice conventions and existence

The Leech VOA is strongly rational and holomorphic by the lattice construction, summarized in [van Ekeren–Möller–Scheithauer, §2.5](https://arxiv.org/pdf/1704.00478#page=7). Use a bimultiplicative sign cocycle and write $`\iota`$ for the **linear** involution negating the oscillators and taking $`e^\alpha`$ to $`e^{-\alpha}`$. The standard unitary form has PCT equal to this operation followed by coefficient conjugation, as in [Dong–Lin, §4.4, Theorem 4.12](https://arxiv.org/pdf/1308.2361#page=24). The full-rank theorem identifies the complex VOA first. Transport the given normalized unitary form to it, then use [Carpi–Kawahigashi–Longo–Weiner, Proposition 5.19](https://arxiv.org/pdf/1503.01260#page=40) to adjust that identification by an automorphism to the standard unitary form and PCT.

Now $`\iota`$ commutes with PCT and fixes every square and the conformal vector. Its fixed algebra loses all currents because the lattice is rootless. This proves existence already.

## Why the squares generate the even oscillator algebra

Here is a short proof for rank at least three, enough for Leech. Choose orthonormal oscillators $`a_i`$. Polarization gives all $`a_i(-1)a_j(-1)\mathbf1`$. For $`i\ne j`$, repeated use of the two individual translations $`L_i(-1),L_j(-1)`$ from the respective diagonal stresses gives


```math
a_i(-m)a_j(-n)\mathbf1\quad(m,n\ge1).
```


Put $`D_i=a_i(-m)a_i(-n)\mathbf1`$. Mode $`(1)`$ of the mixed weight-two state applied to the displayed vector gives $`mD_j+nD_i`$. Interchange the colors and add to obtain $`(m+n)(D_i+D_j)`$. Three colors recover every $`D_i`$ by pairwise sums.

Finally the $`(-1)`$ product of a quadratic oscillator state with a monomial has leading term their concatenation. All contractions have fewer oscillator factors. Induction on length gives every even monomial. The reverse inclusion follows from inversion parity. This is generation under VOA products. A claim about generation by derivatives and normally ordered products alone would be stronger and unnecessary.

## Why compact Galois applies

Let $`T=\operatorname{Hom}(\Lambda,S^1)`$ act by phases on charge spaces and $`G=T\rtimes\langle\iota\rangle`$. This compact Lie group acts faithfully, unitarily and continuously on each finite grade. The torus fixes precisely charge zero. Thus $`V^G=M(1)^+\subset U`$.

Use [Dong–Mason, *Quantum Galois theory for compact Lie groups*, Definition 2 and Theorem 3(A)](https://arxiv.org/pdf/math/9804103#page=2). The intermediate algebra must be simple and orthogonally complemented. Both points follow here.

* PCT stability and the shared conformal vector put the adjoint of each homogeneous $`U`$ mode in the span of $`U`$ modes by invariance. Consequently the graded Hermitian complement $`U^\perp`$ is a $`U`$-module. The same argument inside $`U`$ proves simplicity. A proper ideal misses the vacuum, so its graded complement contains the vacuum and hence generates all of $`U`$.
* In the theorem's decomposition $`\bigoplus_\lambda W_\lambda\otimes M_\lambda`$, the intermediate algebra is $`\bigoplus_\lambda R_\lambda\otimes M_\lambda`$. By unitarity and Schur's lemma, distinct compact types are orthogonal, and the form on each type factors as a fixed invariant form on the irreducible $`W_\lambda`$ times a form on the multiplicity space. Hence the theorem's specific complement $`\bigoplus_\lambda R_\lambda^\perp\otimes M_\lambda`$ equals $`U^\perp`$.

We obtain $`U=V^H`$ for a closed subgroup $`H\le G`$. A subgroup of $`T`$ fixes every current, so $`H`$ contains $`t\iota`$ for some $`t\in T`$. This element is a unitary involution commuting with PCT. Its fixed algebra is eligible and contains $`U`$. Maximality forces equality. Conversely each such fixed algebra is maximal. For instance apply the same correspondence to the finite group $`\langle t\iota\rangle`$ using Theorem 3(B). Its only strictly larger intermediate algebra is $`V`$ itself.

Every $`t`$ has a square root $`s\in T`$, and $`s\iota s^{-1}=t\iota`$. The embedded algebras can differ. On the pair of ground states at $`\pm\alpha`$, the invariant line has slope $`t(-\alpha)`$, which determines the lift as $`\alpha`$ varies. This explains both the uniqueness up to conjugacy and the absence of a distinguished greatest subalgebra.

## Optional elementary replacement for compact Galois

One can see the subgroup directly in the lattice fields. This checks the potentially delicate correspondence step independently.

1. Every normally ordered pair $`:a(m)b(n):`$ preserves $`U`$. Indeed the quadratic states $`a(-r)b(-1)\mathbf1`$ belong to $`U`$ for every $`r\ge1`$. For fixed $`N`$, mode $`(N+r)`$ of this state is
   

```math
\sum_{j\in\mathbb Z}\binom{-j-1}{r-1}:a(j)b(N-j):.
```


   Only finitely many terms act on any given vector, uniformly in $`r`$, by normal ordering. The displayed polynomials as $`r`$ varies span all polynomials in $`j`$, so interpolation isolates each term on that vector.
2. Products of zero modes separate unordered charge pairs $`\{\alpha,-\alpha\}`$, including zero, by their rank-one quadratic forms. Finite interpolation therefore splits each element of $`U`$ into its separate pairs inside $`U`$. In charge zero only even monomials occur. Otherwise subtract the even part, take a nonzero odd homogeneous vector, and differentiate a highest-length monomial down to a nonzero linear oscillator combination using pairs of positive modes. Concretely some derivative of order one less than that odd length is nonzero. A suitable $`L(1)`$ power then yields a current.
3. On a nonzero pair choose $`h`$ with $`(h,\alpha)=1`$. Identify its second Fock space with the first by $`\iota`$. Then $`h(0)a(m)`$ for $`m\ne0`$ acts by the same oscillator on both copies. Both copies are the same simple module for creation and annihilation, with scalar endomorphisms since the vacuum line determines an endomorphism. Thus $`U`$ on this pair is that module times a subspace of $`\mathbb C^2`$. It cannot contain both copies, since the term one order past the leading pole in $`Y(e^\alpha,z)e^{-\alpha}`$ gives a nonzero current. Any occupied pair consequently contributes a line on ground states. PCT exchanges the two coordinates and conjugates, so that line has the form $`e^\alpha+c_\alpha e^{-\alpha}`$ with $`|c_\alpha|=1`$. Reversing the label gives $`c_{-\alpha}=c_\alpha^{-1}`$.
4. Multiply two such states and project to the pair at $`\pm(\alpha+\beta)`$ when $`\alpha+\beta\ne0`$. The leading term there is the corresponding ground pair with slope $`c_\alpha c_\beta`$. The two cocycle factors coincide by bimultiplicativity, and the cross terms have other charges. With $`c_0=1`$ the occupied charges form a subgroup $`L\le\Lambda`$ and the slopes a unitary character. Extend $`t(-\alpha)=c_\alpha`$ from $`L`$ to $`\Lambda`$ by Smith normal form and roots in $`S^1`$.

Thus $`U`$ is exactly the $`t\iota`$ fixed algebra on the retained charges, including **all** ambient oscillators subject to that symmetry. This description also works for lower-rank $`L`$. Extending to all charges gives an eligible enlargement, and once all charges occur there is no further freedom.

## Attempts to weaken the hypotheses

* **One orthonormal basis is insufficient.** Already in $`V_{E_8}`$ take the subgroup generated by torus two-torsion and inversion. These commuting unitary involutions admit a simultaneous real orthonormal eigenbasis in weight one. Every basis square survives. Two-torsion kills every root space because no root lies in $`2E_8`$, and inversion kills the Cartan. Thus the weaker minimum is 8. For the actual theorem a finite test is possible using basis directions and all pairwise sums, by polarization.
* **Dropping PCT permits one-sided charges.** In Leech take $`M(1)^+`$ together with every full Fock space of strictly positive charge for a chosen nonzero real linear functional. Charge addition gives a conformal subalgebra with all the squares and no currents. It contains pure charged ground vectors and cannot sit inside any inversion fixed algebra. A chain union preserves the weakened conditions, so maximal enlargements exist and still fail the conclusion.
* **Dropping maximality leaves many choices**, starting with $`M(1)^+`$ itself. Dropping nonzero ambient currents makes the directional test vacuous on a current-free source. The theorem selects the Leech pair under the stated conditions. It makes no assertion about all current-free holomorphic theories.
