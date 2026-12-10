# An even Heisenberg subalgebra determines Moonshine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private proof.** Let $`V`$ be a strongly rational holomorphic complex VOA of central charge 24 with $`V_1=0`$. Suppose it contains $`H=M(1)^+`$ for a rank-24 Heisenberg space, with the same conformal vector. Then $`V`$ is isomorphic to $`V^\natural`$ as a complex VOA. The inclusion determines an involution conjugate under such an isomorphism to the FLM orbifold sign.

We first prove this for a unitary inclusion, so adjoints of the modes of $`H`$ preserve $`H`$-submodules. The last section removes that condition and unitarity itself. No lattice, finite decomposition or orbifold of $`V`$ is part of the hypothesis. The proof still requires the actual even Heisenberg algebra with all its mode relations.

## 1. The sign for a unitary inclusion

Decompose $`V`$ algebraically into simple ordinary $`H`$-modules. Indeed in the first remaining weight choose a simple Zhu submodule of that finite-dimensional weight space. Its $`H`$-span is simple. Its lowest space is the chosen top by the Zhu top-space property. A proper submodule must miss that top, so its graded orthogonal complement contains the generators and hence the whole span. Now split off the span by graded orthogonal complement in the remaining space. Every weight is exhausted after finitely many choices up to that weight.

By [Dong–Nagatomo, as summarized in Abe–Dong–Li, Theorem 3.3](https://arxiv.org/pdf/math/0310425#page=16), only the following simple types can occur.

* $`H`$ itself occurs once. $`M(1)^-`$ would contribute weight one.
* Nonzero momentum modules $`M(1,\lambda)`$ have a one-dimensional top of weight $`(\lambda,\lambda)/2`$, necessarily an integer at least two. The two signs of the momentum give isomorphic modules.
* The half-integer oscillator module starts at $`24/16=3/2`$. Only its odd oscillator part $`T`$ has integral weights. Its top is at two and has dimension 24.

In particular a nonzero isotropic momentum is excluded by the already occupied vacuum line. Give $`T`$ sign $`-1`$ and the other types sign $`+1`$. [Abe–Dong–Li, Theorems 4.6–4.7](https://arxiv.org/pdf/math/0310425#page=23) imply that every nonzero simple fusion coefficient respects this sign. Restrict the vertex operator to two summands and project onto any third to obtain such an intertwiner. Thus the sign preserves multiplication, independently of any choices of copies. It fixes $`H`$ pointwise. We next show that its negative space is nonzero and determine its entire graded character.

## 2. One trace counts all twisted copies

By [Zhu modularity](https://www.ams.org/jams/1996-9-01/S0894-0347-96-00182-8/S0894-0347-96-00182-8.pdf), the character with shift $`-1`$ is $`j-744`$, so $`\dim V_2=196884`$. The scalar modular multiplier is trivial since the $`T`$-transformation is trivial and generates the abelianization. For any real unit direction $`h`$ in a chosen Euclidean form of the abstract Heisenberg space take


```math
P_h=\left(h(-1)^4-2h(-3)h(-1)+\tfrac32 h(-2)^2\right)\mathbf1 .
```


Commuting $`L_1,L_2`$ through the monomials gives zero, hence this is primary for the common conformal vector. A primary also has its ordinary weight in Zhu’s bracket grading. Its one-point trace is a weight-four cusp form. The potential pole vanishes on the vacuum and the constant vanishes because $`V_1=0`$. Thus the trace vanishes identically.

Average $`o(P_h)`$ over the real unit sphere with total mass one. This operation only uses polynomials in $`h`$ inside $`H`$. No rotation of $`V`$ is assumed. The rank-one eigenvalues used below appear in [Dong–Nagatomo, §3.4](https://arxiv.org/pdf/math/9806051#page=14).

* On $`H_2=\operatorname{Sym}^2(\mathbb C^{24})`$, the 23 mixed pairs with one $`h`$ oscillator each contribute $`-6`$. The transverse pairs contribute zero. The $`h^2`$ line contributes zero as well, since it is the rank-one stress line and $`P_h`$ is primary, or by the direct cancellation $`12-12`$. The trace is $`-138`$.
* A Fock top in weight two has $`(\lambda,\lambda)=4`$. For $`t=(h,\lambda)`$ its eigenvalue is $`t^4-t^2/2`$. The sphere average is


```math
\frac{3\cdot4^2}{24\cdot26}-\frac{4}{2\cdot24}=-\frac1{156}.
```


The sphere identities extend polynomially to complex momenta.
* A $`T`$ top has one half oscillator. In the $`h`$ factor the 23 transverse choices give the even twisted ground value $`3/128`$, and the longitudinal choice gives the odd value $`-45/128`$. The trace per copy is $`3/16`$.

Writing $`m`$ for the number of $`T`$ copies gives


```math
0=-138-\frac{196884-300-24m}{156}+\frac{3m}{16}.
```


Thus $`m=4096`$. The momentum tops contribute 98280 dimensions. In particular the sign $`s`$ really has order two, with trace $`196884-2\cdot24\cdot4096=276`$ at weight two.

There is a shortcut if one wishes to skip the two twisted eigenvalues. The first two bullets alone give an affine equation in $`m`$ with nonzero constant, and its remaining coefficient is universal. Apply the same equation to the standard FLM example, where the multiplicity is $`2^{12}`$ from the irreducible Heisenberg group representation of the nondegenerate space $`\Lambda/2\Lambda`$.

## 3. Recovering the lattice

The full twining series is now


```math
Z_V(s,\tau)=j(\tau)-744-8192\,\operatorname{ch}_T(\tau).
```


This is exactly the trace of the dual sign $`z`$ on the standard FLM extension $`V^\natural=V_\Lambda^+\oplus (V_\Lambda^{\mathrm{tw}})_{\mathbb Z}`$. Indeed the first summand uses ordinary oscillators and the second is $`4096`$ copies of $`T`$ by the FLM construction. Equivalently apply the count above to the standard copy of $`H`$ there.

By [van Ekeren–Möller–Scheithauer, §5, especially Proposition 5.5](https://arxiv.org/pdf/1507.08142#page=13), the $`S`$ transform gives the unique twisted module character with scalar **one**, even before imposing positive twisted weight. The two twisted characters therefore coincide. For the standard sign, the inverse orbifold description identifies the integral part with $`V_\Lambda^-`$ and the other part with the half-integral part of the inversion twist on $`V_\Lambda`$. Their respective lowest weights are 1 and $`3/2`$. The former has dimension 24 at weight one. This follows also by reading the four order-two sectors in [the inverse construction at the end of EMS §5](https://arxiv.org/pdf/1507.08142#page=21), starting on the Leech side. In particular no assumption about the positivity or anomaly of our newly constructed $`s`$ has entered the comparison.

Thus $`s`$ has positive twisted weight one and type zero. By [EMS Theorem 5.16 and its inverse construction](https://arxiv.org/pdf/1507.08142#page=20), its orbifold is strongly rational holomorphic with precisely 24 weight-one states, all in the new summand. [Dong–Mason, Theorem 3(b)](https://arxiv.org/pdf/math/0203005#page=3) identifies this orbifold with the Leech lattice VOA.

The dual sign acts as minus identity on all the currents. After composing with standard inversion it fixes the Heisenberg fields, hence acts by scalars on each lattice Fock space. Nonzero products force those scalars to be a lattice character. Every such character has a square root, and inversion inverts characters, so conjugation by a character identifies the dual sign with standard inversion. Reversing the orbifold gives the FLM extension, respecting the splitting into the fixed and added parts and hence identifying $`s`$ with $`z`$.

## 4. An arbitrary conformal inclusion

The first step deserves care if the embedding need not respect the ambient adjoint. Self-extensions of momentum modules need not split on the strength of the classification of simples. The following argument allows them throughout.

Use [Tanabe, Proposition 4.9 and Corollary 4.10](https://arxiv.org/pdf/2303.15641#page=29), which concern $`H`$ itself. We do not use the existence result there for modules over a lattice fixed algebra.

Let $`F_n`$ be the $`H`$-submodule generated by all $`V_i`$ for $`i\le n`$. We have $`F_0=F_1=H`$. For $`n\ge2`$, the quotient $`F_n/F_{n-1}`$ is generated by its finite space in degree $`n`$ and has no lower degrees. If nonzero, choose a simple Zhu submodule of that top. It cannot be the vacuum top by the conformal weight. Its span is a nonzero quotient of the associated generalized Verma module, which is simple by Corollary 4.10. Quotient out this simple span. The result is again generated by its degree-$`n`$ space, now strictly smaller. Induction proves finite length, with all factors starting at $`n`$. This also proves finite length of each $`F_n`$ and rules out every occurrence of $`M(1)^-`$.

Among the remaining simples, Proposition 4.9 gives vanishing of both extension groups between distinct types and vanishing of twisted self-extensions. Hence each $`F_n`$ is the direct sum of its blocks by simple isomorphism class, a block allowing successive extensions of that one simple. Indeed cross extensions of finite-length objects with disjoint types vanish by induction on length, using the exact sequences for Hom and first Ext. Splitting off disjoint types is canonical since the cross Homs vanish too. Inclusions therefore preserve each block. Each type starts at one specific degree, so its block stabilizes there by the quotient calculation. Taking the union gives an algebraic direct sum of finite-length blocks on $`V`$. The twisted block is a direct sum of copies of $`T`$.

Simple fusion vanishing passes to these blocks. For either input, restrict an intertwiner to a submodule. If this restriction vanishes the intertwiner factors through the quotient. For the output, project to a quotient. If the projection vanishes the image lies in the submodule. Inducting on the three lengths now proves vanishing whenever all simple triples forbid the channel. Projecting the product onto each block therefore gives the same sign automorphism. Zero-mode traces are additive on each finite graded piece of a filtration, so the count is unchanged. Sections 2 and 3 finish the proof.

## 5. The sign also recovers the subalgebra

There is a stronger conclusion about the **image** of the inclusion. It goes to the standard even oscillator subalgebra under the identification above. To see this, retain an insertion $`a\in H`$ in the comparison of §3. Write $`Z_X(a)`$ for the shifted one-point trace on $`X`$ and $`Z_V(s,a)`$ for the trace with $`s`$ inserted. Then


```math
Z_V(a)-Z_V(s,a)=8192\,Z_T(a).
```


This is the very same difference for the standard example, under the abstract identification of the two copies of $`H`$. For bracket-homogeneous $`a`$ the two terms transform under inversion with the same weight factor, by Zhu and the twisted transformation in EMS §5 with $`\lambda_{0,1}=1`$. Consequently


```math
Z_V(a)-Z_{V(s)}(a)
 =
 Z_{V^\natural}(a)-Z_{V^\natural(z)}(a).
```


By linearity this holds on all of $`H`$, extending the ordinary zero-mode convention linearly. The bracket grading is shared because the conformal vectors agree.

Take the constant coefficient. Both untwisted weight-one spaces vanish. Thus the finite-dimensional Zhu module $`V(s)_1`$ has the same traces on all of $`A(H)`$ as the standard $`M(1)^-`$ top in $`V^\natural(z)_1`$. Finite-dimensional characters determine the simple multiplicities here. One can pass to the finite-dimensional image algebra on the sum of the two tops and then to its semisimple quotient to read those multiplicities by matrix blocks. Since the standard top is simple, $`V(s)_1`$ is that same simple top.

Write $`W`$ for the recovered Leech VOA and $`d`$ for the dual involution. Its current space $`W_1`$ is precisely this top as an $`H`$-space. By Tanabe's Corollary 4.10 the $`H`$-span $`D`$ of $`W_1`$ is isomorphic to $`M(1)^-`$. Products of two elements of $`D`$ lie in $`W^d=V^s`$. Here every projection to a momentum block vanishes by Abe–Dong–Li, Theorem 4.7(ii), and the finite-length argument in §4. Hence those products land in $`H`$ itself.

It follows that $`H\oplus D`$ is closed and contains the full Heisenberg VOA generated by $`W_1`$. Equality holds by the graded dimensions. Taking $`d`$-invariants recovers $`H`$ as the standard even part. Reversing the orbifold carries the fixed algebra along, so the claimed identification follows.

In particular the sign determines the image uniquely. For a fixed $`s`$, the extension $`W`$ is unique over $`V^s`$. Indeed the added simple module is prescribed by the integral twisted part. After identifying that module the only product still to compare is its square, which is nonzero by simplicity and lies in a one-dimensional intertwiner space by the order-two fusion table. Rescaling the added module by a square root removes the scalar. The foregoing description inside $`W^d=V^s`$ uses only $`W_1`$ and $`d`$.

Thus in Moonshine these subalgebras correspond equivariantly to conjugates of the FLM sign. This statement leaves the parametrization of each image by the abstract $`H`$ free. It still takes the existence of such a subalgebra as a hypothesis.
